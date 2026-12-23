#!/usr/bin/env python3
"""Reproducible empirical validation of Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET)
against three public real-world epidemiological datasets:
  1. JHU CSSE COVID-19 Global Confirmed Cases (2020-2023)
  2. JHU CSSE COVID-19 US County-Level Confirmed Cases (3,342 counties across 50 states)
  3. WHO / Rivers West Africa Ebola 2014-2015 Outbreak (Guinea, Liberia, Sierra Leone)

Pure Python standard library only. Saves raw CSVs to data/raw/ (gitignored) and writes
complete reproducible metrics + SHA-256 checksums to data/validation_results.json.
"""

import csv
import datetime
import hashlib
import io
import json
import math
import pathlib
import statistics
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
RAW_DIR = ROOT / "data" / "raw"
OUT_JSON = ROOT / "data" / "validation_results.json"

DATASETS = {
    "jhu_global_confirmed": {
        "name": "JHU CSSE COVID-19 Global Confirmed Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_confirmed_global.csv",
        "filename": "time_series_covid19_confirmed_global.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. The Lancet Infectious Diseases, 20(5), 533-534.",
    },
    "jhu_us_confirmed": {
        "name": "JHU CSSE COVID-19 US County-Level Confirmed Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_confirmed_US.csv",
        "filename": "time_series_covid19_confirmed_US.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). JHU CSSE COVID-19 Data Repository (US County Level).",
    },
    "ebola_west_africa_2014": {
        "name": "WHO / Rivers West Africa Ebola 2014-2015 Country Time Series",
        "url": "https://raw.githubusercontent.com/cmrivers/ebola/master/country_timeseries.csv",
        "filename": "ebola_country_timeseries.csv",
        "citation": "Rivers, C. M. (2014-2015). Ebola Outbreak Data Repository (WHO/Ministry of Health situation reports).",
    },
}


def download_dataset(key: str):
    RAW_DIR.mkdir(parents=True, exist_ok=True)
    meta = DATASETS[key]
    dest = RAW_DIR / meta["filename"]
    if not dest.exists():
        req = urllib.request.Request(meta["url"], headers={"User-Agent": "PHSET-OpenData-Validator/1.0"})
        with urllib.request.urlopen(req, timeout=60) as resp:
            raw = resp.read()
        dest.write_bytes(raw)
    else:
        raw = dest.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()
    rows = list(csv.reader(io.StringIO(raw.decode("utf-8", errors="replace"))))
    return rows, {
        "name": meta["name"],
        "url": meta["url"],
        "citation": meta["citation"],
        "bytes": len(raw),
        "sha256": sha256,
        "rows": len(rows) - 1,
    }


def gen_binom(x: float, j: int) -> float:
    res = 1.0
    for i in range(j):
        res *= (x - i) / (i + 1)
    return res


def pade_P(n: int, nu: float, w: float) -> float:
    return sum(gen_binom(n + nu, j) * gen_binom(n - nu, n - j) * (w ** j) for j in range(n + 1))


def pade_Q(n: int, nu: float, w: float) -> float:
    return sum(gen_binom(n - nu, j) * gen_binom(n + nu, n - j) * (w ** j) for j in range(n + 1))


def compute_test1_pade_hit():
    scenarios = [
        {"label": "Seasonal Influenza", "R0": 1.5, "CV": 1.0, "nu": 0.5},
        {"label": "Ebola (West Africa 2014)", "R0": 2.0, "CV": 1.0, "nu": 0.5},
        {"label": "SARS-CoV-2 Wild-Type (CV=1.0)", "R0": 3.0, "CV": 1.0, "nu": 0.5},
        {"label": "SARS-CoV-2 Wild-Type (CV=sqrt(2))", "R0": 3.0, "CV": math.sqrt(2.0), "nu": 1.0 / 3.0},
        {"label": "SARS-CoV-2 Alpha/Delta", "R0": 5.0, "CV": 1.0, "nu": 0.5},
        {"label": "Measles (CV=1/sqrt(2))", "R0": 12.0, "CV": math.sqrt(0.5), "nu": 2.0 / 3.0},
    ]
    out = []
    for s in scenarios:
        R0, nu = s["R0"], s["nu"]
        w = 1.0 / R0
        hom = 1.0 - w
        exact = 1.0 - (w ** nu)
        lo1 = 1.0 - pade_P(1, nu, w) / pade_Q(1, nu, w)
        hi1 = 1.0 - w * pade_Q(1, 1.0 - nu, w) / pade_P(1, 1.0 - nu, w)
        lo2 = 1.0 - pade_P(2, nu, w) / pade_Q(2, nu, w)
        hi2 = 1.0 - w * pade_Q(2, 1.0 - nu, w) / pade_P(2, 1.0 - nu, w)
        assert 0.0 < lo1 < lo2 < exact < hi2 < hi1 < hom
        out.append({
            "label": s["label"],
            "R0": R0,
            "CV": round(s["CV"], 4),
            "nu": round(nu, 6),
            "hit_homogeneous": round(hom, 6),
            "hit_exact": round(exact, 6),
            "pade1_lower": round(lo1, 6),
            "pade1_upper": round(hi1, 6),
            "pade1_width": round(hi1 - lo1, 6),
            "pade2_lower": round(lo2, 6),
            "pade2_upper": round(hi2, 6),
            "pade2_width": round(hi2 - lo2, 6),
            "contraction_ratio": round((hi2 - lo2) / (hi1 - lo1), 6),
        })
    return out


def fit_ggm_early(cum_series, min_c=100, days=45):
    start = next((i for i, c in enumerate(cum_series) if c >= min_c), None)
    if start is None or start + days >= len(cum_series):
        return None
    xs, ys = [], []
    for t in range(start + 3, min(start + days, len(cum_series) - 4)):
        c_mid = cum_series[t]
        dc = (cum_series[t + 3] - cum_series[t - 4]) / 7.0
        if c_mid > 0 and dc > 0:
            xs.append(math.log(c_mid))
            ys.append(math.log(dc))
    if len(xs) < 10:
        return None
    mx, my = statistics.mean(xs), statistics.mean(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if sxx == 0:
        return None
    q = sxy / sxx
    b = my - q * mx
    sse_ggm = sum((y - (b + q * x)) ** 2 for x, y in zip(xs, ys))
    b_exp = my - mx
    sse_exp = sum((y - (b_exp + x)) ** 2 for x, y in zip(xs, ys))
    sst = sum((y - my) ** 2 for y in ys)
    r2_ggm = 1.0 - sse_ggm / sst if sst > 0 else 0.0
    r2_exp = 1.0 - sse_exp / sst if sst > 0 else 0.0
    n = len(xs)
    aic_ggm = n * math.log(max(sse_ggm / n, 1e-12)) + 4.0
    aic_exp = n * math.log(max(sse_exp / n, 1e-12)) + 2.0
    df_eff = round(1.0 / (1.0 - q), 3) if 0.0 < q < 0.99 else None
    note = "sub-exponential"
    if q >= 0.95:
        note = "near-exponential_exception"
    elif q < 0.0:
        note = "rapid_policy_downturn"
    return {
        "n_points": n,
        "q": round(q, 4),
        "d_f_eff": df_eff,
        "r2_ggm": round(r2_ggm, 4),
        "r2_exp": round(r2_exp, 4),
        "delta_aic": round(aic_exp - aic_ggm, 2),
        "c_start": cum_series[start],
        "c_end": cum_series[min(start + days, len(cum_series) - 1)],
        "regime_note": note,
    }


def ols2(x1, x2, y):
    n = len(y)
    s0 = float(n)
    s1, s2 = sum(x1), sum(x2)
    s11 = sum(a * a for a in x1)
    s12 = sum(a * b for a, b in zip(x1, x2))
    s22 = sum(b * b for b in x2)
    sy = sum(y)
    s1y = sum(a * b for a, b in zip(x1, y))
    s2y = sum(a * b for a, b in zip(x2, y))
    A = [[s0, s1, s2, sy], [s1, s11, s12, s1y], [s2, s12, s22, s2y]]
    for i in range(3):
        piv = A[i][i]
        if abs(piv) < 1e-12:
            return None
        for j in range(i, 4):
            A[i][j] /= piv
        for k in range(3):
            if k != i:
                f = A[k][i]
                for j in range(i, 4):
                    A[k][j] -= f * A[i][j]
    b0, b1, b2 = A[0][3], A[1][3], A[2][3]
    sse = sum((yi - (b0 + b1 * a + b2 * b)) ** 2 for a, b, yi in zip(x1, x2, y))
    my = sy / n
    sst = sum((yi - my) ** 2 for yi in y)
    return b0, b1, b2, sse, (1.0 - sse / sst if sst > 0 else 0.0)


def fit_full_wave_phs(cum_series, min_c=100, win=110):
    start = next((i for i, c in enumerate(cum_series) if c >= min_c), None)
    if start is None or start + win >= len(cum_series):
        return None
    pts = []
    for t in range(start + 4, start + win - 3):
        dc = (cum_series[t + 3] - cum_series[t - 4]) / 7.0
        if cum_series[t] > 0 and dc > 1.0:
            pts.append((t - start, cum_series[t], dc))
    if len(pts) < 30:
        return None
    c_max = max(p[1] for p in pts)
    peak_pt = max(pts, key=lambda p: p[2])
    best_phs = None
    best_sir = None
    for mult in [1.02, 1.05, 1.10, 1.15, 1.25, 1.40, 1.60, 2.00]:
        K = c_max * mult
        x1 = [math.log(c) for _, c, _ in pts]
        x2 = [math.log(1.0 - c / K) for _, c, _ in pts]
        y = [math.log(dc) for _, _, dc in pts]
        res = ols2(x1, x2, y)
        if res is not None:
            b0, q, beta, sse, r2 = res
            if 0.1 < q <= 1.25 and 0.05 < beta <= 10.0:
                if best_phs is None or sse < best_phs["sse"]:
                    nu = 1.0 / beta
                    best_phs = {
                        "q": q, "beta": beta, "nu": nu, "K": K, "sse": sse, "r2": r2,
                        "n": len(pts), "b0": b0,
                    }
        diffs = [yi - a - b for a, b, yi in zip(x1, x2, y)]
        b0_s = statistics.mean(diffs)
        sse_s = sum((d - b0_s) ** 2 for d in diffs)
        my = statistics.mean(y)
        sst = sum((yi - my) ** 2 for yi in y)
        r2_s = 1.0 - sse_s / sst if sst > 0 else 0.0
        if best_sir is None or sse_s < best_sir["sse"]:
            best_sir = {"K": K, "sse": sse_s, "r2": r2_s}
    if best_phs is None:
        return None
    n = best_phs["n"]
    aic_phs = n * math.log(max(best_phs["sse"] / n, 1e-12)) + 8.0
    aic_sir = n * math.log(max(best_sir["sse"] / n, 1e-12)) + 4.0
    obs_peak_frac = peak_pt[1] / best_phs["K"]
    pred_peak_frac = (best_phs["q"] * best_phs["nu"]) / (best_phs["q"] * best_phs["nu"] + 1.0)
    ident_flag = "well_identified"
    if best_phs["beta"] < 0.8:
        ident_flag = "incomplete_wave_unidentifiable_beta"
    elif best_phs["q"] > 1.0:
        ident_flag = "rapid_npi_confounded"
    return {
        "n_points": n,
        "q": round(best_phs["q"], 4),
        "beta": round(best_phs["beta"], 4),
        "nu": round(best_phs["nu"], 4),
        "K_fit": round(best_phs["K"], 1),
        "r2_phs": round(best_phs["r2"], 4),
        "r2_sir": round(best_sir["r2"], 4),
        "delta_aic": round(aic_sir - aic_phs, 2),
        "obs_peak_frac": round(obs_peak_frac, 4),
        "pred_peak_frac": round(pred_peak_frac, 4),
        "identifiability": ident_flag,
    }


def fit_prepeak_ggm(cum, min_c=50):
    start = next((i for i, c in enumerate(cum) if c >= min_c), None)
    if start is None or start + 20 >= len(cum):
        return None
    inc = [(cum[t + 3] - cum[t - 4]) / 7.0 if t >= 4 and t + 3 < len(cum) else 0.0 for t in range(len(cum))]
    end_lim = min(start + 75, len(cum) - 4)
    peak_t = max(range(start + 10, end_lim), key=lambda t: inc[t])
    if peak_t - start < 14:
        return None
    xs, ys = [], []
    for t in range(start + 4, peak_t + 1):
        if cum[t] > 0 and inc[t] > 0:
            xs.append(math.log(cum[t]))
            ys.append(math.log(inc[t]))
    if len(xs) < 10:
        return None
    mx, my = statistics.mean(xs), statistics.mean(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if sxx == 0:
        return None
    q = sxy / sxx
    b = my - q * mx
    sse_g = sum((y - (b + q * x)) ** 2 for x, y in zip(xs, ys))
    b_e = my - mx
    sse_e = sum((y - (b_e + x)) ** 2 for x, y in zip(xs, ys))
    sst = sum((y - my) ** 2 for y in ys)
    return {
        "q": round(q, 4),
        "r2_ggm": round(1.0 - sse_g / sst if sst > 0 else 0.0, 4),
        "r2_exp": round(1.0 - sse_e / sst if sst > 0 else 0.0, 4),
        "window_days": peak_t - start,
    }


def compute_weekday_profile(hdr_dates, cum_series, start_idx=50, end_idx=170):
    # Parse M/D/YY dates
    dow_totals = [0.0] * 7
    dow_counts = [0] * 7
    for idx in range(max(1, start_idx), min(end_idx, len(cum_series))):
        diff = max(0, cum_series[idx] - cum_series[idx - 1])
        m, d, y = hdr_dates[idx].split("/")
        dt = datetime.date(2000 + int(y), int(m), int(d))
        wd = dt.weekday()  # 0=Mon .. 6=Sun
        dow_totals[wd] += diff
        dow_counts[wd] += 1
    means = [dow_totals[i] / max(1, dow_counts[i]) for i in range(7)]
    avg = sum(means) / 7.0
    rel = [round(m / avg, 4) if avg > 0 else 1.0 for m in means]
    return {
        "mon_to_sun_relative": rel,
        "min_day_rel": min(rel),
        "max_day_rel": max(rel),
        "weekend_vs_weekday_ratio": round(((rel[5] + rel[6]) / 2.0) / (sum(rel[:5]) / 5.0), 4),
    }


def main():
    g_rows, g_meta = download_dataset("jhu_global_confirmed")
    u_rows, u_meta = download_dataset("jhu_us_confirmed")
    e_rows, e_meta = download_dataset("ebola_west_africa_2014")

    # Aggregate global by country
    g_dates = g_rows[0][4:]
    by_country = {}
    for row in g_rows[1:]:
        c = row[1]
        vals = [int(float(v)) if v else 0 for v in row[4:]]
        if c not in by_country:
            by_country[c] = vals
        else:
            by_country[c] = [a + b for a, b in zip(by_country[c], vals)]

    targets = [
        "Italy", "Germany", "Spain", "France", "United Kingdom", "US",
        "Brazil", "India", "Sweden", "Japan", "Korea, South", "Australia",
    ]

    # Test 2: Early 45-day GGM
    early_covid = {}
    for c in targets:
        res = fit_ggm_early(by_country[c], min_c=100, days=45)
        if res:
            early_covid[c] = res

    # Ebola 2014-2015 early growth
    ehdr = e_rows[0]
    edata = sorted(e_rows[1:], key=lambda r: int(r[1]))
    early_ebola = {}
    for col in ["Cases_Guinea", "Cases_Liberia", "Cases_SierraLeone"]:
        ci = ehdr.index(col)
        pts = [(int(r[1]), float(r[ci])) for r in edata if r[ci] != ""]
        xs, ys = [], []
        for i in range(1, len(pts)):
            d0, c0 = pts[i - 1]
            d1, c1 = pts[i]
            if d1 > d0 and c1 > c0 and c0 >= 50 and d1 <= 200:
                xs.append(math.log(0.5 * (c0 + c1)))
                ys.append(math.log((c1 - c0) / (d1 - d0)))
        mx, my = statistics.mean(xs), statistics.mean(ys)
        sxx = sum((x - mx) ** 2 for x in xs)
        sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        q = sxy / sxx
        b = my - q * mx
        sse_g = sum((y - (b + q * x)) ** 2 for x, y in zip(xs, ys))
        b_e = my - mx
        sse_e = sum((y - (b_e + x)) ** 2 for x, y in zip(xs, ys))
        sst = sum((y - my) ** 2 for y in ys)
        early_ebola[col.replace("Cases_", "")] = {
            "n_points": len(xs),
            "q": round(q, 4),
            "d_f_eff": round(1.0 / (1.0 - q), 3) if q < 0.99 else None,
            "r2_ggm": round(1.0 - sse_g / sst, 4),
            "r2_exp": round(1.0 - sse_e / sst, 4),
        }

    # Test 3: Full 110-day PHS-GEM wave fit
    full_waves = {}
    for c in targets:
        res = fit_full_wave_phs(by_country[c], min_c=100, win=110)
        if res:
            full_waves[c] = res

    # Test 4: US County -> State -> Nation hierarchical spatial scaling
    date_start = 11
    states = {}
    county_first = []
    county_series_top = []
    active_counties = [0] * 180
    for r in u_rows[1:]:
        st, admin = r[6], r[5]
        if not admin or st in (
            "Diamond Princess", "Grand Princess", "American Samoa",
            "Guam", "Northern Mariana Islands", "Puerto Rico", "Virgin Islands",
        ):
            continue
        vals = [int(float(v)) if v else 0 for v in r[date_start:date_start + 180]]
        if st not in states:
            states[st] = [0] * 180
        for d in range(180):
            states[st][d] += vals[d]
            if vals[d] >= 10:
                active_counties[d] += 1
        first10 = next((d for d, v in enumerate(vals) if v >= 10), None)
        if first10 is not None and vals[150] > 0:
            county_first.append((first10, vals[150], st, admin))
        if vals[120] >= 2000:
            county_series_top.append((f"{admin}, {st}", vals))

    us_nat = [sum(states[st][d] for st in states) for d in range(180)]
    nat_fit = fit_prepeak_ggm(us_nat, min_c=100)
    st_fits = [fit_prepeak_ggm(states[st], min_c=50) for st in states]
    st_fits = [x for x in st_fits if x is not None and x["r2_ggm"] > 0.7]
    co_fits = [fit_prepeak_ggm(vals, min_c=20) for _, vals in county_series_top]
    co_fits = [x for x in co_fits if x is not None and x["r2_ggm"] > 0.7]

    xs_sz = [math.log(c[1]) for c in county_first]
    ys_day = [c[0] for c in county_first]
    mx, my = statistics.mean(xs_sz), statistics.mean(ys_day)
    r_corr = sum((x - mx) * (y - my) for x, y in zip(xs_sz, ys_day)) / math.sqrt(
        sum((x - mx) ** 2 for x in xs_sz) * sum((y - my) ** 2 for y in ys_day)
    )
    sorted_c = sorted(county_first, key=lambda x: x[1], reverse=True)
    top10 = [x[0] for x in sorted_c[:len(sorted_c) // 10]]
    bot50 = [x[0] for x in sorted_c[len(sorted_c) // 2:]]
    col_fit = fit_prepeak_ggm(active_counties, min_c=20)

    # Sample 180 points for scatter plot (deterministic stratified sample of counties)
    step = max(1, len(sorted_c) // 220)
    county_scatter_sample = [
        {"log_cases_d150": round(math.log10(c[1]), 3), "arrival_day": c[0]}
        for c in sorted_c[::step]
    ]
    # Colonization frontier time series (days 40..150)
    frontier_series = [
        {"day": d, "active_counties": active_counties[d]}
        for d in range(40, 151)
    ]

    # Test 5: Empirical weekday reporting asymmetry (Spring 2020)
    weekday_profiles = {
        c: compute_weekday_profile(g_dates, by_country[c], start_idx=50, end_idx=170)
        for c in ["US", "Germany", "United Kingdom", "Italy", "Japan"]
    }

    results = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "datasets": {
            "jhu_global_confirmed": g_meta,
            "jhu_us_confirmed": u_meta,
            "ebola_west_africa_2014": e_meta,
        },
        "test1_pade_hit_envelopes": compute_test1_pade_hit(),
        "test2_early_subexponential": {
            "covid19_countries": early_covid,
            "covid19_summary": {
                "n_countries": len(early_covid),
                "median_q": round(statistics.median(v["q"] for v in early_covid.values()), 4),
                "mean_q": round(statistics.mean(v["q"] for v in early_covid.values()), 4),
                "frac_q_lt_1": f"{sum(v['q'] < 1.0 for v in early_covid.values())}/{len(early_covid)}",
            },
            "ebola_2014_countries": early_ebola,
        },
        "test3_full_wave_phs_gem": full_waves,
        "test4_us_spatial_hierarchy": {
            "national_prepeak": nat_fit,
            "states_summary": {
                "n": len(st_fits),
                "median_q": round(statistics.median(x["q"] for x in st_fits), 4),
                "q25": round(statistics.quantiles([x["q"] for x in st_fits], n=4)[0], 4),
                "q75": round(statistics.quantiles([x["q"] for x in st_fits], n=4)[2], 4),
                "frac_q_lt_1": f"{sum(x['q'] < 1.0 for x in st_fits)}/{len(st_fits)}",
            },
            "large_counties_summary": {
                "n": len(co_fits),
                "median_q": round(statistics.median(x["q"] for x in co_fits), 4),
                "q25": round(statistics.quantiles([x["q"] for x in co_fits], n=4)[0], 4),
                "q75": round(statistics.quantiles([x["q"] for x in co_fits], n=4)[2], 4),
                "frac_q_lt_1": f"{sum(x['q'] < 1.0 for x in co_fits)}/{len(co_fits)}",
            },
            "county_colonization_frontier": {
                "fit": col_fit,
                "max_active_counties_day180": max(active_counties),
                "series": frontier_series,
            },
            "core_periphery_arrival": {
                "n_counties": len(county_first),
                "pearson_r_logsize_arrival": round(r_corr, 4),
                "top10pct_hub_median_day": round(statistics.median(top10), 1),
                "bottom50pct_periphery_median_day": round(statistics.median(bot50), 1),
                "arrival_gap_days": round(statistics.median(bot50) - statistics.median(top10), 1),
                "scatter_sample": county_scatter_sample,
            },
        },
        "test5_weekday_reporting_and_covering": {
            "erdos5_schedule": [[0, 2], [0, 3], [1, 4], [5, 6], [7, 12]],
            "erdos5_reciprocal_sum": "4/3",
            "weekday_profiles": weekday_profiles,
        },
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON} ({OUT_JSON.stat().st_size} bytes)")
    print("Datasets SHA-256:")
    for k, m in results["datasets"].items():
        print(f"  {k}: {m['bytes']} bytes, sha256={m['sha256'][:16]}...")
    print("US Frontier:", results["test4_us_spatial_hierarchy"]["county_colonization_frontier"]["fit"])
    print("Core-Periphery:", {k: v for k, v in results["test4_us_spatial_hierarchy"]["core_periphery_arrival"].items() if k != "scatter_sample"})
    print("Weekday profiles (weekend/weekday ratio):", {k: v["weekend_vs_weekday_ratio"] for k, v in weekday_profiles.items()})


if __name__ == "__main__":
    main()
