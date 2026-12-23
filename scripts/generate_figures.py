#!/usr/bin/env python3
"""Generate four publication-quality vector SVG figures from `data/validation_results.json`.
Pure Python standard library only.
"""

import json
import math
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_JSON = ROOT / "data" / "validation_results.json"
FIG_DIR = ROOT / "figures"

FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"


def esc(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def svg_header(w: int, h: int, title: str) -> str:
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">\n'
        f'  <title>{esc(title)}</title>\n'
        f'  <rect width="{w}" height="{h}" fill="#ffffff"/>\n'
        f'  <style>\n'
        f'    text {{ font-family: {FONT}; fill: #1f2937; }}\n'
        f'    .title {{ font-size: 15px; font-weight: 700; }}\n'
        f'    .subtitle {{ font-size: 11px; fill: #4b5563; }}\n'
        f'    .axis-label {{ font-size: 11px; font-weight: 600; }}\n'
        f'    .tick {{ font-size: 10px; fill: #374151; }}\n'
        f'    .legend {{ font-size: 10px; }}\n'
        f'    .note {{ font-size: 9.5px; fill: #4b5563; }}\n'
        f'  </style>\n'
    )


def gen_binom(x: float, j: int) -> float:
    r = 1.0
    for i in range(j):
        r *= (x - i) / (i + 1)
    return r


def pade_P(n: int, nu: float, w: float) -> float:
    return sum(gen_binom(n + nu, j) * gen_binom(n - nu, n - j) * (w ** j) for j in range(n + 1))


def pade_Q(n: int, nu: float, w: float) -> float:
    return sum(gen_binom(n - nu, j) * gen_binom(n + nu, n - j) * (w ** j) for j in range(n + 1))


def make_fig1(res: dict) -> str:
    W, H = 760, 400
    out = [svg_header(W, H, "Figure 1: Pade (n, n) Rational Envelopes for Heterogeneous Herd Immunity")]
    out.append(f'  <text x="20" y="24" class="title">Figure 1. Certified (n, n)-Padé Rational Envelopes for Heterogeneous Herd Immunity</text>')
    out.append(f'  <text x="20" y="40" class="subtitle">Left: Continuous HIT curves p_c(ν, R_0) = 1 − R_0^(−ν) vs. homogeneous 1 − 1/R_0 (CV = 1, ν = 1/2). Right: Exact bracket widths across 6 pathogens.</text>')

    # Panel A: R0 from 1.0 to 12.0, HIT 0 to 1
    x0, y0, pw, ph = 65, 65, 320, 270
    def sx(r0): return x0 + (r0 - 1.0) / 11.0 * pw
    def sy(v): return y0 + ph - v * ph

    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    for tick in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        yy = sy(tick)
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-8}" y="{yy+3:.1f}" text-anchor="end" class="tick">{int(tick*100)}%</text>')
    for r0 in [1, 2, 4, 6, 8, 10, 12]:
        xx = sx(r0)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{r0}</text>')

    # Curves for nu = 0.5
    r0s = [1.05 + i * 0.15 for i in range(74)]
    pts_hom = " ".join(f"{sx(r):.1f},{sy(1 - 1/r):.1f}" for r in r0s)
    pts_ex = " ".join(f"{sx(r):.1f},{sy(1 - (1/r)**0.5):.1f}" for r in r0s)
    pts_lo1 = [f"{sx(r):.1f},{sy(1 - pade_P(1, 0.5, 1/r)/pade_Q(1, 0.5, 1/r)):.1f}" for r in r0s]
    pts_hi1 = [f"{sx(r):.1f},{sy(1 - (1/r)*pade_Q(1, 0.5, 1/r)/pade_P(1, 0.5, 1/r)):.1f}" for r in reversed(r0s)]
    pts_lo2 = [f"{sx(r):.1f},{sy(1 - pade_P(2, 0.5, 1/r)/pade_Q(2, 0.5, 1/r)):.1f}" for r in r0s]
    pts_hi2 = [f"{sx(r):.1f},{sy(1 - (1/r)*pade_Q(2, 0.5, 1/r)/pade_P(2, 0.5, 1/r)):.1f}" for r in reversed(r0s)]

    out.append(f'  <polygon points="{" ".join(pts_lo1 + pts_hi1)}" fill="#93c5fd" fill-opacity="0.35"/>')
    out.append(f'  <polygon points="{" ".join(pts_lo2 + pts_hi2)}" fill="#2563eb" fill-opacity="0.45"/>')
    out.append(f'  <polyline points="{pts_hom}" fill="none" stroke="#dc2626" stroke-width="2" stroke-dasharray="5,3"/>')
    out.append(f'  <polyline points="{pts_ex}" fill="none" stroke="#1e3a8a" stroke-width="2"/>')

    # Mark Flu, Ebola, SARS-CoV-2, Delta
    for r0, lbl in [(1.5, "Flu"), (2.0, "Ebola"), (3.0, "WT"), (5.0, "Delta")]:
        ex = 1.0 - (1.0 / r0) ** 0.5
        out.append(f'  <circle cx="{sx(r0):.1f}" cy="{sy(ex):.1f}" r="3.5" fill="#1e3a8a" stroke="#fff"/>')
        out.append(f'  <text x="{sx(r0)+5:.1f}" y="{sy(ex)+12:.1f}" class="note">{lbl}</text>')

    # Legend Panel A
    lx, ly = x0 + 145, y0 + 185
    out.append(f'  <rect x="{lx}" y="{ly}" width="166" height="74" fill="#ffffff" fill-opacity="0.92" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <line x1="{lx+8}" y1="{ly+15}" x2="{lx+26}" y2="{ly+15}" stroke="#dc2626" stroke-width="2" stroke-dasharray="5,3"/>')
    out.append(f'  <text x="{lx+32}" y="{ly+18}" class="legend">Homogeneous 1 − 1/R₀</text>')
    out.append(f'  <line x1="{lx+8}" y1="{ly+32}" x2="{lx+26}" y2="{ly+32}" stroke="#1e3a8a" stroke-width="2"/>')
    out.append(f'  <text x="{lx+32}" y="{ly+35}" class="legend">Exact 1 − R₀^(−1/2)</text>')
    out.append(f'  <rect x="{lx+8}" y="{ly+43}" width="18" height="9" fill="#93c5fd" fill-opacity="0.5"/>')
    out.append(f'  <text x="{lx+32}" y="{ly+51}" class="legend">(1,1)-Padé envelope</text>')
    out.append(f'  <rect x="{lx+8}" y="{ly+58}" width="18" height="9" fill="#2563eb" fill-opacity="0.55"/>')
    out.append(f'  <text x="{lx+32}" y="{ly+66}" class="legend">(2,2)-Padé envelope</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Basic Reproduction Number R₀</text>')
    out.append(f'  <text x="18" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 18 {y0+ph/2})" class="axis-label">Herd-Immunity Threshold p_c</text>')

    # Panel B: Bar chart of log10 bracket widths (Padé 1 vs Padé 2)
    bx0, by0, bpw, bph = 445, 65, 295, 270
    out.append(f'  <rect x="{bx0}" y="{by0}" width="{bpw}" height="{bph}" fill="#f9fafb" stroke="#d1d5db"/>')
    items = res["test1_pade_hit_envelopes"]
    short_names = ["Flu (1.5)", "Ebola (2)", "SC2 CV=1", "SC2 CV=√2", "Delta (5)", "Measles"]
    # Plot log10(width) from -5 to 0
    def by(w_val):
        lv = max(-5.0, min(0.0, math.log10(max(w_val, 1e-6))))
        return by0 + bph - (lv + 5.0) / 5.0 * bph

    for p in [-5, -4, -3, -2, -1, 0]:
        yy = by0 + bph - (p + 5) / 5.0 * bph
        out.append(f'  <line x1="{bx0}" y1="{yy:.1f}" x2="{bx0+bpw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{bx0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">10^{p}</text>')

    grp_w = bpw / len(items)
    for idx, it in enumerate(items):
        gx = bx0 + idx * grp_w + 8
        y1 = by(it["pade1_width"])
        y2 = by(it["pade2_width"])
        out.append(f'  <rect x="{gx:.1f}" y="{y1:.1f}" width="14" height="{by0+bph-y1:.1f}" fill="#60a5fa"/>')
        out.append(f'  <rect x="{gx+16:.1f}" y="{y2:.1f}" width="14" height="{by0+bph-y2:.1f}" fill="#1d4ed8"/>')
        out.append(f'  <text x="{gx+15:.1f}" y="{by0+bph+14}" text-anchor="middle" class="tick">{esc(short_names[idx])}</text>')

    out.append(f'  <text x="{bx0+bpw/2}" y="{by0+bph+34}" text-anchor="middle" class="axis-label">Pathogen Scenario (R₀)</text>')
    out.append(f'  <text x="{bx0-38}" y="{by0+bph/2}" text-anchor="middle" transform="rotate(-90 {bx0-38} {by0+bph/2})" class="axis-label">Envelope Width (log scale)</text>')
    out.append(f'  <rect x="{bx0+10}" y="{by0+8}" width="145" height="36" fill="#fff" fill-opacity="0.9" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{bx0+16}" y="{by0+15}" width="10" height="8" fill="#60a5fa"/>')
    out.append(f'  <text x="{bx0+30}" y="{by0+22}" class="legend">(1,1)-Padé width</text>')
    out.append(f'  <rect x="{bx0+16}" y="{by0+29}" width="10" height="8" fill="#1d4ed8"/>')
    out.append(f'  <text x="{bx0+30}" y="{by0+36}" class="legend">(2,2)-Padé width</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig2(res: dict) -> str:
    W, H = 760, 400
    us = res["test4_us_spatial_hierarchy"]
    fr = us["county_colonization_frontier"]
    cp = us["core_periphery_arrival"]
    out = [svg_header(W, H, "Figure 2: US 3,342-County Hierarchical Spatial Scaling & Core-Periphery Asymmetry")]
    out.append('  <text x="20" y="24" class="title">Figure 2. Real Open-Data Validation on 3,342 US Counties (JHU CSSE Spring 2020)</text>')
    out.append(f'  <text x="20" y="40" class="subtitle">Left: County colonization frontier matches S_4^n planar law (q={fr["fit"]["q"]:.3f}, R²={fr["fit"]["r2_ggm"]:.3f} vs Exp R²={fr["fit"]["r2_exp"]:.3f}). Right: Core-periphery arrival gap ({cp["arrival_gap_days"]:.0f}d, r={cp["pearson_r_logsize_arrival"]:.3f}).</text>')

    # Panel A: Colonization frontier (active counties >= 10 cases, days 40..150)
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    ser = fr["series"]
    max_c = 3000.0
    def sx(d): return x0 + (d - 40.0) / 110.0 * pw
    def sy(c): return y0 + ph - min(c, max_c) / max_c * ph

    for tick in [0, 500, 1000, 1500, 2000, 2500, 3000]:
        yy = sy(tick)
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick}</text>')
    for d in [40, 60, 80, 100, 120, 140]:
        xx = sx(d)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{d}</text>')

    pts = " ".join(f"{sx(p['day']):.1f},{sy(p['active_counties']):.1f}" for p in ser)
    out.append(f'  <polyline points="{pts}" fill="none" stroke="#0f766e" stroke-width="2.5"/>')
    # Inset box summarizing County -> State -> Nation q jump
    bx, by_in = x0 + 12, y0 + 12
    out.append(f'  <rect x="{bx}" y="{by_in}" width="188" height="78" fill="#ffffff" fill-opacity="0.93" stroke="#99f6e4" rx="4"/>')
    out.append(f'  <text x="{bx+8}" y="{by_in+16}" class="axis-label">Hierarchical Scale Shift (q):</text>')
    out.append(f'  <text x="{bx+8}" y="{by_in+32}" class="legend">• County Frontier: q = {fr["fit"]["q"]:.3f} (S₄ⁿ ≈ 0.50)</text>')
    out.append(f'  <text x="{bx+8}" y="{by_in+47}" class="legend">• US Counties (n={us["large_counties_summary"]["n"]}): med q = {us["large_counties_summary"]["median_q"]:.3f}</text>')
    out.append(f'  <text x="{bx+8}" y="{by_in+61}" class="legend">• US States (n={us["states_summary"]["n"]}): med q = {us["states_summary"]["median_q"]:.3f}</text>')
    out.append(f'  <text x="{bx+8}" y="{by_in+74}" class="legend">• US National: q = {us["national_prepeak"]["q"]:.3f} (Hanoi jump)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Days Since 2020-01-22</text>')
    out.append(f'  <text x="16" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 16 {y0+ph/2})" class="axis-label">US Counties with ≥ 10 Cases</text>')

    # Panel B: Core-Periphery arrival scatter (log10 cases day 150 vs arrival day)
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def psx(lx): return px0 + max(0.0, min(5.5, lx - 0.5)) / 5.0 * ppw
    def psy(day): return py0 + pph - max(0.0, min(180.0, day)) / 180.0 * pph

    for d in [0, 30, 60, 90, 120, 150, 180]:
        yy = psy(d)
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{d}</text>')
    for lx in [1, 2, 3, 4, 5]:
        xx = psx(lx)
        out.append(f'  <line x1="{xx:.1f}" y1="{py0+pph}" x2="{xx:.1f}" y2="{py0+pph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{py0+pph+16}" text-anchor="middle" class="tick">10^{lx}</text>')

    for pt in cp["scatter_sample"]:
        out.append(f'  <circle cx="{psx(pt["log_cases_d150"]):.1f}" cy="{psy(pt["arrival_day"]):.1f}" r="2.3" fill="#2563eb" fill-opacity="0.55"/>')

    # Horizontal dashed lines for Top-10% hub median vs Bottom-50% periphery median
    yh = psy(cp["top10pct_hub_median_day"])
    yp = psy(cp["bottom50pct_periphery_median_day"])
    out.append(f'  <line x1="{px0}" y1="{yh:.1f}" x2="{px0+ppw}" y2="{yh:.1f}" stroke="#dc2626" stroke-width="1.5" stroke-dasharray="4,3"/>')
    out.append(f'  <text x="{px0+ppw-5}" y="{yh-4:.1f}" text-anchor="end" class="note" fill="#b91c1c">Top-10% hubs med: Day {cp["top10pct_hub_median_day"]:.0f}</text>')
    out.append(f'  <line x1="{px0}" y1="{yp:.1f}" x2="{px0+ppw}" y2="{yp:.1f}" stroke="#7c3aed" stroke-width="1.5" stroke-dasharray="4,3"/>')
    out.append(f'  <text x="{px0+ppw-5}" y="{yp-4:.1f}" text-anchor="end" class="note" fill="#6d28d9">Bottom-50% periphery med: Day {cp["bottom50pct_periphery_median_day"]:.0f}</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">County Cumulative Cases at Day 150 (log scale)</text>')
    out.append(f'  <text x="{px0-38}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-38} {py0+pph/2})" class="axis-label">First Day ≥ 10 Cases</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig3(res: dict) -> str:
    W, H = 760, 410
    fw = res["test3_full_wave_phs_gem"]
    out = [svg_header(W, H, "Figure 3: Global COVID-19 First-Wave PHS-GEM vs Homogeneous SIR")]
    out.append('  <text x="20" y="24" class="title">Figure 3. Full First-Wave Validation: PHS-GEM vs. Homogeneous SIR (JHU Global, 110d)</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Explained variance R² (PHS-GEM vs. SIR). Right: Right-skewed peak burden C_peak/K &lt; 0.50 (highlighting honest identifiability caveats).</text>')

    countries = ["Germany", "Italy", "United Kingdom", "US", "Spain", "France", "Australia", "Korea, South", "Japan", "Sweden", "Brazil"]
    short = {"United Kingdom": "UK", "Korea, South": "S. Korea", "Australia": "Australia", "Germany": "Germany",
             "Italy": "Italy", "Spain": "Spain", "France": "France", "US": "US", "Japan": "Japan", "Sweden": "Sweden", "Brazil": "Brazil"}

    # Panel A: Horizontal grouped R² bar chart
    x0, y0, pw, ph = 90, 65, 290, 290
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    for tick in [0.0, 0.25, 0.5, 0.75, 1.0]:
        xx = x0 + tick * pw
        out.append(f'  <line x1="{xx:.1f}" y1="{y0}" x2="{xx:.1f}" y2="{y0+ph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+15}" text-anchor="middle" class="tick">{tick:.2f}</text>')

    row_h = ph / len(countries)
    for idx, c in enumerate(countries):
        d = fw[c]
        ry = y0 + idx * row_h + 4
        w_phs = max(0.0, min(1.0, d["r2_phs"])) * pw
        w_sir = max(0.0, min(1.0, d["r2_sir"])) * pw
        col_phs = "#0f766e" if d["identifiability"] == "well_identified" else "#d97706"
        out.append(f'  <rect x="{x0}" y="{ry:.1f}" width="{w_phs:.1f}" height="8.5" fill="{col_phs}"/>')
        out.append(f'  <rect x="{x0}" y="{ry+9.5:.1f}" width="{w_sir:.1f}" height="8.5" fill="#9ca3af"/>')
        out.append(f'  <text x="{x0-6}" y="{ry+13:.1f}" text-anchor="end" class="tick">{esc(short[c])}</text>')

    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Goodness of Fit (R² on log dC/dt)</text>')
    # Legend Panel A
    out.append(f'  <rect x="{x0+8}" y="{y0+ph-52}" width="170" height="46" fill="#fff" fill-opacity="0.92" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{x0+14}" y="{y0+ph-45}" width="10" height="8" fill="#0f766e"/>')
    out.append(f'  <text x="{x0+28}" y="{y0+ph-38}" class="legend">PHS-GEM (well-identified)</text>')
    out.append(f'  <rect x="{x0+14}" y="{y0+ph-32}" width="10" height="8" fill="#d97706"/>')
    out.append(f'  <text x="{x0+28}" y="{y0+ph-25}" class="legend">PHS-GEM (NPI/unclosed caveat)</text>')
    out.append(f'  <rect x="{x0+14}" y="{y0+ph-19}" width="10" height="8" fill="#9ca3af"/>')
    out.append(f'  <text x="{x0+28}" y="{y0+ph-12}" class="legend">Homogeneous SIR (q=1, ν=1)</text>')

    # Panel B: Observed vs Predicted Peak Fraction C_peak / K
    px0, py0, ppw, pph = 445, 65, 295, 290
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def psx(v): return px0 + min(0.85, max(0.0, v)) / 0.85 * ppw
    def psy(v): return py0 + pph - min(0.85, max(0.0, v)) / 0.85 * pph

    for v in [0.0, 0.2, 0.4, 0.5, 0.6, 0.8]:
        xx, yy = psx(v), psy(v)
        out.append(f'  <line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0+pph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{py0+pph+15}" text-anchor="middle" class="tick">{v:.1f}</text>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{v:.1f}</text>')

    # Diagonal y=x and symmetric SIR reference lines at 0.50
    out.append(f'  <line x1="{psx(0):.1f}" y1="{psy(0):.1f}" x2="{psx(0.85):.1f}" y2="{psy(0.85):.1f}" stroke="#6b7280" stroke-dasharray="4,3"/>')
    out.append(f'  <line x1="{psx(0.5):.1f}" y1="{py0}" x2="{psx(0.5):.1f}" y2="{py0+pph}" stroke="#dc2626" stroke-width="1.2" stroke-dasharray="3,3"/>')
    out.append(f'  <line x1="{px0}" y1="{psy(0.5):.1f}" x2="{px0+ppw}" y2="{psy(0.5):.1f}" stroke="#dc2626" stroke-width="1.2" stroke-dasharray="3,3"/>')
    out.append(f'  <text x="{psx(0.52):.1f}" y="{py0+14}" class="note" fill="#b91c1c">SIR symmetry = 0.50</text>')

    for c in countries:
        d = fw[c]
        if d["identifiability"] == "incomplete_wave_unidentifiable_beta":
            continue
        cx, cy = psx(d["pred_peak_frac"]), psy(d["obs_peak_frac"])
        col = "#0f766e" if d["identifiability"] == "well_identified" else "#d97706"
        out.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="4.5" fill="{col}" stroke="#fff"/>')
        out.append(f'  <text x="{cx+6:.1f}" y="{cy+3:.1f}" class="note">{esc(short[c])}</text>')

    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">Predicted Peak Burden qν/(qν + 1)</text>')
    out.append(f'  <text x="{px0-36}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-36} {py0+pph/2})" class="axis-label">Observed Peak Burden C_peak / K</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig4(res: dict) -> str:
    W, H = 760, 400
    out = [svg_header(W, H, "Figure 4: Hanoi-Sierpinski Mobility Paradox & Covering-System Surveillance")]
    out.append('  <text x="20" y="24" class="title">Figure 4. Hanoi–Sierpiński Mobility Paradox &amp; Periodic Surveillance Blind-Spot Profile</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Sub-exponential Frame–Stewart transit Φ₄(n) vs. Sierpiński 2ⁿ−1 (log₁₀ scale). Right: Empirical JHU day-of-week reporting dips vs. covering barrier.</text>')

    # Panel A: n = 1..15, log10 of sierpDiam(n) vs frameStewart4(n)
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def tri_root(i):
        k = 0
        while (k + 1) * (k + 2) // 2 <= i:
            k += 1
        return k
    ns = list(range(1, 16))
    fs4 = [sum(2 ** tri_root(i) for i in range(n)) for n in ns]
    sd = [2 ** n - 1 for n in ns]
    max_ly = 5.0
    def sx(n): return x0 + (n - 1) / 14.0 * pw
    def sy(v): return y0 + ph - math.log10(max(1, v)) / max_ly * ph

    for p in range(6):
        yy = y0 + ph - p / max_ly * ph
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">10^{p}</text>')
    for n in [1, 3, 5, 7, 9, 11, 13, 15]:
        xx = sx(n)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{n}</text>')

    pts_sd = " ".join(f"{sx(n):.1f},{sy(v):.1f}" for n, v in zip(ns, sd))
    pts_fs = " ".join(f"{sx(n):.1f},{sy(v):.1f}" for n, v in zip(ns, fs4))
    out.append(f'  <polyline points="{pts_sd}" fill="none" stroke="#dc2626" stroke-width="2.2"/>')
    out.append(f'  <polyline points="{pts_fs}" fill="none" stroke="#1d4ed8" stroke-width="2.2"/>')
    for n, vs, vf in zip(ns, sd, fs4):
        out.append(f'  <circle cx="{sx(n):.1f}" cy="{sy(vs):.1f}" r="2.8" fill="#dc2626"/>')
        out.append(f'  <circle cx="{sx(n):.1f}" cy="{sy(vf):.1f}" r="2.8" fill="#1d4ed8"/>')

    out.append(f'  <rect x="{x0+12}" y="{y0+12}" width="208" height="58" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <line x1="{x0+18}" y1="{y0+25}" x2="{x0+36}" y2="{y0+25}" stroke="#dc2626" stroke-width="2.2"/>')
    out.append(f'  <text x="{x0+42}" y="{y0+28}" class="legend">Sierpiński diam(S_p^n) = 2ⁿ − 1</text>')
    out.append(f'  <line x1="{x0+18}" y1="{y0+41}" x2="{x0+36}" y2="{y0+41}" stroke="#1d4ed8" stroke-width="2.2"/>')
    out.append(f'  <text x="{x0+42}" y="{y0+44}" class="legend">Hanoi transit Φ₄(n) (4× lower n≥7)</text>')
    out.append(f'  <text x="{x0+18}" y="{y0+60}" class="note">Simultaneously: hub density 6/(5np) &lt; 1/(p+1)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Hierarchy Depth n (Scales)</text>')
    out.append(f'  <text x="16" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 16 {y0+ph/2})" class="axis-label">Worst-Case Transit Steps (log₁₀)</text>')

    # Panel B: Empirical weekday reporting asymmetry (US & UK) vs uniform baseline 1.0
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    days = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
    wp = res["test5_weekday_reporting_and_covering"]["weekday_profiles"]
    us_rel = wp["US"]["mon_to_sun_relative"]
    uk_rel = wp["United Kingdom"]["mon_to_sun_relative"]
    def bsy(v): return py0 + pph - min(1.4, max(0.0, v)) / 1.4 * pph

    for v in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.2, 1.4]:
        yy = bsy(v)
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{v:.1f}</text>')
    out.append(f'  <line x1="{px0}" y1="{bsy(1.0):.1f}" x2="{px0+ppw}" y2="{bsy(1.0):.1f}" stroke="#059669" stroke-width="1.5" stroke-dasharray="4,3"/>')

    gw = ppw / 7.0
    for i, d in enumerate(days):
        gx = px0 + i * gw + 6
        yu = bsy(us_rel[i])
        yk = bsy(uk_rel[i])
        out.append(f'  <rect x="{gx:.1f}" y="{yu:.1f}" width="13" height="{py0+pph-yu:.1f}" fill="#3b82f6"/>')
        out.append(f'  <rect x="{gx+14:.1f}" y="{yk:.1f}" width="13" height="{py0+pph-yk:.1f}" fill="#f97316"/>')
        out.append(f'  <text x="{gx+13:.1f}" y="{py0+pph+15}" text-anchor="middle" class="tick">{d}</text>')

    out.append(f'  <rect x="{px0+10}" y="{py0+10}" width="218" height="48" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{px0+16}" y="{py0+17}" width="10" height="8" fill="#3b82f6"/>')
    out.append(f'  <text x="{px0+30}" y="{py0+24}" class="legend">US daily share (wknd/wkdy = {wp["US"]["weekend_vs_weekday_ratio"]:.2f})</text>')
    out.append(f'  <rect x="{px0+16}" y="{py0+30}" width="10" height="8" fill="#f97316"/>')
    out.append(f'  <text x="{px0+30}" y="{py0+37}" class="legend">UK daily share (wknd/wkdy = {wp["United Kingdom"]["weekend_vs_weekday_ratio"]:.2f})</text>')
    out.append(f'  <text x="{px0+16}" y="{py0+52}" class="note">Covering theorem: zero blind-spots ⇒ ∑ 1/mᵢ ≥ 1</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">Day of Week (Spring 2020 JHU Reports)</text>')
    out.append(f'  <text x="{px0-36}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-36} {py0+pph/2})" class="axis-label">Relative Daily Reporting Share</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def main():
    res = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    figs = {
        "fig1_pade_hit_envelopes.svg": make_fig1(res),
        "fig2_us_hierarchy_sierpinski_hanoi.svg": make_fig2(res),
        "fig3_global_waves_phs_vs_sir.svg": make_fig3(res),
        "fig4_mobility_paradox_covering.svg": make_fig4(res),
    }
    for name, content in figs.items():
        p = FIG_DIR / name
        p.write_text(content, encoding="utf-8")
        print(f"Wrote {p.name} ({len(content)} bytes)")


if __name__ == "__main__":
    main()
