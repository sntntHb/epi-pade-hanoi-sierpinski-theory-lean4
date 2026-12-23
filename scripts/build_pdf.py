#!/usr/bin/env python3
"""Build a self-contained print-ready HTML manuscript embedding all four vector SVG figures,
ready for headless Chrome PDF compilation (`paper/manuscript.pdf`).
"""

import html
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "validation_results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
OUT_HTML = ROOT / "paper" / "manuscript_print.html"


def load_svg(name: str) -> str:
    return (FIG_DIR / name).read_text(encoding="utf-8")


def main():
    t1_rows = []
    for s in DATA["test1_pade_hit_envelopes"]:
        t1_rows.append(
            f"<tr><td>{html.escape(s['label'])}</td><td>{s['R0']}</td><td>{s['nu']:.3f}</td>"
            f"<td>{s['hit_homogeneous']:.4f}</td><td>{s['hit_exact']:.6f}</td>"
            f"<td>[{s['pade1_lower']:.4f}, {s['pade1_upper']:.4f}]</td>"
            f"<td>[{s['pade2_lower']:.6f}, {s['pade2_upper']:.6f}]</td>"
            f"<td><strong>{s['pade2_width']:.6f}</strong></td></tr>"
        )

    t3_rows = []
    order = ["Germany", "Italy", "United Kingdom", "US", "Spain", "France", "Japan", "Korea, South", "Australia", "Sweden", "Brazil"]
    status_map = {
        "well_identified": "Well-identified",
        "rapid_npi_confounded": "NPI-confounded",
        "incomplete_wave_unidentifiable_beta": "Incomplete wave",
    }
    for c in order:
        d = DATA["test3_full_wave_phs_gem"][c]
        st = "Batch-report peak" if c == "France" else status_map[d["identifiability"]]
        t3_rows.append(
            f"<tr><td>{html.escape(c)}</td><td>{d['q']:.3f}</td><td>{d['beta']:.2f}</td>"
            f"<td>{d['nu']:.3f}</td><td><strong>{d['r2_phs']:.4f}</strong></td>"
            f"<td>{d['r2_sir']:.4f}</td><td>{d['delta_aic']:+.1f}</td>"
            f"<td>{d['obs_peak_frac']:.4f}</td><td>{d['pred_peak_frac']:.4f}</td><td>{st}</td></tr>"
        )

    us = DATA["test4_us_spatial_hierarchy"]
    eb = DATA["test2_early_subexponential"]["ebola_2014_countries"]

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET)</title>
<style>
  @page {{ size: A4; margin: 18mm 16mm 18mm 16mm; }}
  body {{ font-family: 'Georgia', 'Times New Roman', serif; font-size: 10.2pt; line-height: 1.46; color: #111827; max-width: 780px; margin: 0 auto; }}
  h1 {{ font-size: 16.5pt; line-height: 1.25; text-align: center; margin-bottom: 6px; color: #0f172a; }}
  .meta {{ text-align: center; font-size: 9.5pt; color: #475569; margin-bottom: 14px; font-family: system-ui, sans-serif; }}
  .abstract {{ background: #f8fafc; border-left: 3.5px solid #1d4ed8; padding: 10px 14px; margin: 12px 0 16px 0; font-size: 9.6pt; }}
  h2 {{ font-size: 12.2pt; color: #0f172a; border-bottom: 1px solid #cbd5e1; padding-bottom: 3px; margin-top: 18px; page-break-after: avoid; }}
  h3 {{ font-size: 10.6pt; color: #1e3a8a; margin-top: 12px; page-break-after: avoid; }}
  .thm {{ background: #f9fafb; border: 1px solid #e2e8f0; border-left: 3px solid #0f766e; padding: 8px 12px; margin: 9px 0; page-break-inside: avoid; }}
  .thm-title {{ font-weight: 700; color: #0f172a; }}
  .eq {{ text-align: center; margin: 7px 0; font-style: italic; font-size: 10.4pt; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 8.6pt; margin: 10px 0 14px 0; font-family: system-ui, sans-serif; page-break-inside: avoid; }}
  th, td {{ border-bottom: 1px solid #e2e8f0; padding: 4.5px 6px; text-align: left; }}
  th {{ background: #f1f5f9; font-weight: 700; color: #0f172a; }}
  .fig {{ margin: 14px 0; text-align: center; page-break-inside: avoid; }}
  .fig svg {{ max-width: 100%; height: auto; }}
  .cap {{ font-size: 8.8pt; color: #475569; font-family: system-ui, sans-serif; margin-top: 4px; text-align: left; }}
  .caveat {{ background: #fffbeb; border: 1px solid #fde68a; border-left: 3.5px solid #d97706; padding: 9px 13px; margin: 10px 0; font-size: 9.5pt; page-break-inside: avoid; }}
  code {{ font-family: 'Consolas', monospace; font-size: 8.8pt; background: #f1f5f9; padding: 1px 3px; border-radius: 2px; }}
</style>
</head>
<body>
<h1>Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET):<br/>Lean 4 Formalization and Multi-Scale Open-Data Empirical Validation</h1>
<div class="meta">
  <strong>Keito Takeyama</strong> &nbsp;|&nbsp; December 23, 2026 &nbsp;|&nbsp; Release <code>v1.0.0</code><br/>
  Lean 4.36.0 (<code>Init</code>-only, 2,593 lines, 222 theorems, 699 audited declarations, 0 warnings, standard axioms only)<br/>
  Repository: <code>https://github.com/sntntHb/epi-pade-hanoi-sierpinski-theory-lean4</code>
</div>

<div class="abstract">
  <strong>Abstract.</strong> Classical homogeneous SIR models predict pure exponential early growth (<i>q</i> = 1), symmetric logistic peaks (<i>C</i><sub>peak</sub>/<i>K</i> = 1/2), and high homogeneous herd-immunity thresholds (<i>p</i><sub>c</sub><sup>hom</sup> = 1 &minus; <i>R</i><sub>0</sub><sup>&minus;1</sup>). We establish <em>Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET)</em> by synthesizing two prior machine-checked Lean 4 suites: (1) effective (<i>n</i>, <i>n</i>)-Padé rational approximation, valuation-cone uniqueness, and covering-system density barriers from <code>effective-pade-baker-lean4</code> (DOI: <code>10.5281/zenodo.24786370</code>), and (2) hierarchical Sierpiński (<i>S<sub>p</sub><sup>n</sup></i>) vs. Hanoi (<i>H<sub>p</sub><sup>n</sup></i>) transit, domination, and sentinel metric-dimension theorems from <code>form-20490-hanoi-sierpinski</code> (Concept DOI: <code>10.5281/zenodo.24711642</code>). Over any ordered field, we machine-check exact Padé Wronskian and 5-step nested rational envelopes for heterogeneous herd immunity <i>p</i><sub>c</sub>(&nu;, <i>R</i><sub>0</sub>) = 1 &minus; <i>R</i><sub>0</sub><sup>&minus;&nu;</sup>, irreversible unique variant takeover, a zero-blind-spot periodic surveillance budget barrier (&sum; 1/<i>m<sub>i</sub></i> &ge; 1), the Hanoi–Sierpiński Mobility Paradox, and the unified PHS-GEM right-skewed peak theorem <i>C</i><sub>peak</sub>/<i>K</i> = <i>q</i>&nu;/(<i>q</i>&nu;+1) &lt; 1/2. Testing PHSET on JHU CSSE Global COVID-19 (12 countries), JHU CSSE US County-Level COVID-19 (3,342 counties), and WHO/Rivers 2014–2015 West Africa Ebola confirms planar <i>S</i><sub>4</sub><sup><i>n</i></sup> county-frontier scaling (<i>q</i> = 0.5059, <i>R</i><sup>2</sup> = 0.9916 vs. exponential <i>R</i><sup>2</sup> = 0.0457), hierarchical scale elevation (0.57 &rarr; 0.81), a 51-day core–periphery arrival gap (<i>r</i> = &minus;0.799), and large full-wave PHS-GEM gains (&Delta;AIC = +80.8 to +426.6), while transparently documenting empirical exceptions and identifiability limits.
</div>

<h2>1. Unified Mathematical Formulation &amp; Ancestor Synthesis</h2>
<p>PHSET couples hierarchical fractal/shortcut contact geometry (<i>S<sub>p</sub><sup>n</sup></i> vs. <i>H<sub>p</sub><sup>n</sup></i>) with Gamma-distributed susceptibility heterogeneity (&nu; = (1 + CV<sup>2</sup>)<sup>&minus;1</sup> &isin; (0, 1]) in the unified differential law:</p>
<div class="eq">dC/dt = r &middot; C(t)<sup>q</sup> &middot; (1 &minus; C(t)/K)<sup>1/&nu;</sup>, &nbsp;&nbsp;&nbsp; q = 1 &minus; 1/d<sub>f</sub> &isin; (0, 1], &nbsp;&nbsp; &nu; = (1 + CV<sup>2</sup>)<sup>&minus;1</sup> &isin; (0, 1].</div>
<p>On a rigid <i>p</i>-branching Sierpiński contact hierarchy <i>S<sub>p</sub><sup>n</sup></i> (diameter 2<sup><i>n</i></sup> &minus; 1, fractal dimension <i>d<sub>f</sub></i> = log<sub>2</sub> <i>p</i>), spatial colonization obeys sub-exponential polynomial growth with <i>q</i> = 1 &minus; 1/<i>d<sub>f</sub></i> (yielding <i>q</i> = 1/2 on planar <i>S</i><sub>4</sub><sup><i>n</i></sup> and <i>q</i> = 2/3 on cubic <i>S</i><sub>8</sub><sup><i>n</i></sup>). Adding cross-hierarchy mobility shortcuts (Hanoi topology <i>H<sub>p</sub><sup>n</sup></i>) collapses worst-case transit to the sub-exponential Frame–Stewart scale &Phi;<sub><i>p</i></sub>(<i>n</i>) and introduces strict core–periphery non-self-centeredness (rad &lt; diam), while simultaneously collapsing intervention-hub density.</p>

<h2>2. Machine-Checked Theorems in Standalone Lean 4.36.0</h2>

<div class="thm">
  <span class="thm-title">Theorem 1 (Padé Wronskian &amp; 5-Step Strict HIT Nesting — <code>pade_wronskian_12_exact</code>, <code>hitPade_strict_nesting</code>).</span>
  For any ordered field <i>K</i>, 0 &lt; &nu; &lt; 1, and 0 &lt; <i>w</i> = 1/<i>R</i><sub>0</sub> &lt; 1, the denominator-cleared (1,1) and (2,2) Padé polynomials satisfy
  <i>P</i><sub>1</sub>(&nu;, <i>w</i>)<i>Q</i><sub>2</sub>(&nu;, <i>w</i>) &minus; <i>P</i><sub>2</sub>(&nu;, <i>w</i>)<i>Q</i><sub>1</sub>(&nu;, <i>w</i>) = 2&nu;(1 &minus; &nu;<sup>2</sup>)(1 &minus; <i>w</i>)<sup>3</sup> &gt; 0,
  and the two-sided rational herd-immunity envelopes obey the strict chain
  0 &lt; <i>p</i><sub>c</sub><sup>(1),&minus;</sup> &lt; <i>p</i><sub>c</sub><sup>(2),&minus;</sup> &lt; <i>p</i><sub>c</sub><sup>(2),+</sup> &lt; <i>p</i><sub>c</sub><sup>(1),+</sup> &lt; 1 &minus; <i>w</i> = <i>p</i><sub>c</sub><sup>hom</sup>(<i>R</i><sub>0</sub>),
  with exact fifth-power dual gap <i>P</i><sub>2</sub>(&nu;, <i>w</i>)<i>P</i><sub>2</sub>(1&minus;&nu;, <i>w</i>) &minus; <i>wQ</i><sub>2</sub>(1&minus;&nu;, <i>w</i>)<i>Q</i><sub>2</sub>(&nu;, <i>w</i>) = (1&minus;<i>w</i>)<sup>5</sup>&nu;(1&minus;&nu;<sup>2</sup>)(2&minus;&nu;) &gt; 0 and algebraic power soundness for &nu; &isin; {1/2, 1/3, 2/3}.
</div>

<div class="thm">
  <span class="thm-title">Theorem 2 (Variant Takeover Uniqueness &amp; Covering-System Surveillance Barrier — <code>variant_takeover_irreversible</code>, <code>surveillance_covering_rate_ge_one</code>).</span>
  (a) Under strict growth-rate separation 0 &lt; <i>R<sub>A</sub></i> &lt; <i>R<sub>B</sub></i>, <i>I<sub>B</sub></i>(<i>t</i>)/<i>I<sub>A</sub></i>(<i>t</i>) is strictly increasing, exact ties are unique, and takeover is irreversible; on the resonance ray <i>R<sub>A</sub><sup>w</sup></i> = <i>R<sub>B</sub><sup>u</sup></i>, <i>I<sub>B</sub></i>(<i>ku</i>)/<i>I<sub>A</sub></i>(<i>kw</i>) = <i>b</i>/<i>a</i> is invariant.
  (b) Any finite periodic surveillance schedule <i>S</i> = {{(<i>a<sub>i</sub></i>, <i>m<sub>i</sub></i>)}} covering every day without blind spots satisfies &sum; 1/<i>m<sub>i</sub></i> &ge; 1; Erdős's 5-cohort schedule achieves 0 blind spots at budget 4/3.
</div>

<div class="thm">
  <span class="thm-title">Theorem 3 (Hanoi–Sierpiński Mobility Paradox &amp; Right-Skewed Peak Burden — <code>mobility_paradox_master</code>, <code>phsPeakFraction_lt_half</code>).</span>
  (a) For all <i>p</i> &ge; 10 and <i>n</i> &ge; 4, cross-hierarchy Hanoi shortcuts simultaneously collapse transit (&Phi;<sub>4</sub>(<i>n</i>) &lt; 2<sup><i>n</i></sup> &minus; 1, and 4&Phi;<sub>4</sub>(<i>n</i>) &le; 2<sup><i>n</i></sup> &minus; 1 for <i>n</i> &ge; 7), shrink connected containment backbones (<i>p</i> + 1 &lt; 2<i>p</i> &minus; 2), lower Nagura intervention-hub density (6(<i>p</i>+1) &lt; 5<i>np</i>), and preserve linear-in-<i>p</i> sentinel localization (9(<i>p</i>&minus;1)+1 &lt; <i>p</i><sup>3</sup>).
  (b) The unique peak incidence of <i>dC/dt</i> = <i>rC<sup>q</sup></i>(1 &minus; <i>C</i>/<i>K</i>)<sup>1/&nu;</sup> occurs at <i>C</i><sub>peak</sub>/<i>K</i> = <i>q</i>&nu;/(<i>q</i>&nu; + 1), which is strictly less than 1/2 whenever 0 &lt; <i>q</i>&nu; &lt; 1.
</div>

<div class="fig">
  {load_svg("fig1_pade_hit_envelopes.svg")}
  <div class="cap"><strong>Figure 1.</strong> Certified (1,1) and (2,2)-Padé two-sided rational envelopes for heterogeneous herd immunity <i>p</i><sub>c</sub>(&nu;, <i>R</i><sub>0</sub>) = 1 &minus; <i>R</i><sub>0</sub><sup>&minus;&nu;</sup> across six pathogen scenarios, verified in Lean 4 (5 concrete <code>RatQ</code> witnesses) and 10,000 randomized <code>Fraction</code> trials.</div>
</div>

<table>
  <thead>
    <tr><th>Pathogen Scenario</th><th><i>R</i><sub>0</sub></th><th>&nu;</th><th>Homog.</th><th>Exact HIT</th><th>(1,1)-Padé</th><th>(2,2)-Padé</th><th>(2,2) Width</th></tr>
  </thead>
  <tbody>
    {"".join(t1_rows)}
  </tbody>
</table>

<h2>3. Empirical Validation on Real Open Epidemiological Datasets</h2>
<p>We tested PHSET against three publicly verifiable open datasets (downloaded with SHA-256 checksums by <code>scripts/validate_open_data.py</code>): JHU CSSE Global COVID-19 Confirmed (1.82 MB, 289 series), JHU CSSE US County-Level COVID-19 (17.80 MB, 3,342 counties), and WHO/Rivers 2014–2015 West Africa Ebola (5.67 KB, 122 rows).</p>

<h3>3.1 US 3,342-County Hierarchical Spatial Scaling (Sierpiński <i>S</i><sub>4</sub><sup><i>n</i></sup> vs. Hanoi <i>H<sub>p</sub><sup>n</sup></i>)</h3>
<ul>
  <li><strong>Planar <i>S</i><sub>4</sub><sup><i>n</i></sup> Colonization Frontier:</strong> The count of US counties reaching &ge;10 cases follows <strong><i>q</i> = {us['county_colonization_frontier']['fit']['q']:.4f}</strong> (effective fractal dimension <i>d<sub>f</sub></i> = 2.024 &approx; log<sub>2</sub> 4 = 2.000), achieving <strong><i>R</i><sup>2</sup><sub>GGM</sub> = {us['county_colonization_frontier']['fit']['r2_ggm']:.4f}</strong> vs. exponential <strong><i>R</i><sup>2</sup><sub>Exp</sub> = {us['county_colonization_frontier']['fit']['r2_exp']:.4f}</strong>.</li>
  <li><strong>Hierarchical Aggregation Jump:</strong> Median pre-peak <i>q</i> is <strong>{us['large_counties_summary']['median_q']:.4f}</strong> across {us['large_counties_summary']['n']} large US counties ({us['large_counties_summary']['frac_q_lt_1']} &lt; 1) and <strong>{us['states_summary']['median_q']:.4f}</strong> across {us['states_summary']['n']} US states ({us['states_summary']['frac_q_lt_1']} = 100% &lt; 1), jumping to <strong>{us['national_prepeak']['q']:.4f}</strong> at the US national aggregate as cross-state mobility shortcuts (<i>H<sub>p</sub><sup>n</sup></i>) superimpose parallel state waves.</li>
  <li><strong>Core–Periphery Arrival Gap (rad &lt; diam):</strong> Across {us['core_periphery_arrival']['n_counties']:,} US counties, Pearson <i>r</i>(log size, arrival day) = <strong>{us['core_periphery_arrival']['pearson_r_logsize_arrival']:.4f}</strong>, with top-10% hub counties reaching &ge;10 cases at median Day {us['core_periphery_arrival']['top10pct_hub_median_day']:.0f} vs. Day {us['core_periphery_arrival']['bottom50pct_periphery_median_day']:.0f} for bottom-50% peripheral counties (<strong>{us['core_periphery_arrival']['arrival_gap_days']:.0f}-day gap</strong>).</li>
</ul>

<div class="fig">
  {load_svg("fig2_us_hierarchy_sierpinski_hanoi.svg")}
  <div class="cap"><strong>Figure 2.</strong> Multi-scale JHU CSSE US county validation showing the planar <i>S</i><sub>4</sub><sup><i>n</i></sup> colonization frontier (left) and the 51-day core–periphery arrival asymmetry mirroring Hanoi non-self-centeredness rad(<i>H<sub>p</sub><sup>n</sup></i>) &lt; diam(<i>H<sub>p</sub><sup>n</sup></i>) (right).</div>
</div>

<h3>3.2 Global COVID-19 First Waves &amp; 2014–2015 West Africa Ebola</h3>
<p>In early 45-day growth, 12/12 COVID-19 countries had <i>q</i> &lt; 1 (median 0.6622; including non-lockdown Sweden at <i>q</i> = 0.5869, <i>R</i><sup>2</sup> = 0.9262 vs. 0.4675 Exp), and all three 2014–2015 West Africa Ebola nations also exhibited <i>q</i> &lt; 1: Guinea (<i>q</i> = {eb['Guinea']['q']:.3f}), Liberia (<i>q</i> = {eb['Liberia']['q']:.3f}, <i>R</i><sup>2</sup> = {eb['Liberia']['r2_ggm']:.3f}), and Sierra Leone (<i>q</i> = {eb['SierraLeone']['q']:.3f}). Full 110-day PHS-GEM fits strongly outperform homogeneous SIR across all 11–12 countries:</p>

<table>
  <thead>
    <tr><th>Country</th><th><i>q</i></th><th>&beta;=1/&nu;</th><th>&nu;</th><th><i>R</i><sup>2</sup><sub>PHS</sub></th><th><i>R</i><sup>2</sup><sub>SIR</sub></th><th>&Delta;AIC</th><th>Obs. Peak</th><th>Pred. Peak</th><th>Diagnostic Status</th></tr>
  </thead>
  <tbody>
    {"".join(t3_rows)}
  </tbody>
</table>

<div class="fig">
  {load_svg("fig3_global_waves_phs_vs_sir.svg")}
  <div class="cap"><strong>Figure 3.</strong> Full 110-day first-wave PHS-GEM vs. homogeneous SIR goodness-of-fit (left) and right-skewed peak burden validation <i>C</i><sub>peak</sub>/<i>K</i> &lt; 0.50 (right), explicitly distinguishing well-identified waves (teal) from NPI-confounded or incomplete waves (amber).</div>
</div>

<div class="fig">
  {load_svg("fig4_mobility_paradox_covering.svg")}
  <div class="cap"><strong>Figure 4.</strong> Theoretical Hanoi–Sierpiński Mobility Paradox transit collapse &Phi;<sub>4</sub>(<i>n</i>) &ll; 2<sup><i>n</i></sup> &minus; 1 (left) and empirical JHU Spring 2020 day-of-week reporting dips illustrating periodic surveillance blind spots relative to the covering-system barrier &sum; 1/<i>m<sub>i</sub></i> &ge; 1 (right).</div>
</div>

<h2>4. Scope, Empirical Discrepancies, and Limitations</h2>
<div class="caveat">
  <strong>Honest Scientific Boundaries &amp; Discrepancies:</strong>
  <ol style="margin: 5px 0 0 18px; padding: 0;">
    <li><strong>Formal vs. Empirical Scope:</strong> Lean 4.36.0 machine-checks the mathematical theorems of the deterministic PHSET model, <em>not</em> that human populations are exact Sierpiński/Hanoi graphs or Gamma susceptibility pools.</li>
    <li><strong>Near-Exponential Exception (Japan):</strong> In its early 45-day window, Japan showed <i>q</i> = 0.9902 (&Delta;AIC = &minus;1.96), indistinguishable from pure exponential growth (<i>q</i> = 1).</li>
    <li><strong>NPI–Heterogeneity Confounding:</strong> Rapid non-pharmaceutical interventions (South Korea &beta; = 5.03, Australia &beta; = 2.59, Japan) brake incidence sharply and are statistically confounded with intrinsic susceptibility heterogeneity CV<sup>2</sup> = &beta; &minus; 1.</li>
    <li><strong>Incomplete-Wave &amp; Reporting Artifacts:</strong> Unfinished waves within the 110-day window (Brazil, India, Sweden) make &beta; unidentifiable (&beta; &lt; 0.3). France's observed <i>C</i><sub>peak</sub>/<i>K</i> = 0.5856 reflects an April 2020 retrospective nursing-home batch addition, and UK/US weekend reporting ratios (0.755 / 0.898) confirm real-world periodic surveillance gaps.</li>
  </ol>
</div>

<h2>5. References</h2>
<ol style="font-size: 9pt; line-height: 1.4;">
  <li>Takeyama, K. (2026). <em>Effective 2-Variable Padé–Baker Lower Bounds and Non-Coprime / Asymmetric-Valuation Bennett–Pillai Infinite Families in Lean 4</em>. Zenodo, DOI: <code>10.5281/zenodo.24786370</code>.</li>
  <li>Takeyama, K. (2026). <em>Form-20490: Hanoi–Sierpiński Graph Invariants, Frame–Stewart Optimality, Metric Dimension, and Domination in Lean 4</em>. Zenodo, Concept DOI: <code>10.5281/zenodo.24711642</code>.</li>
  <li>Viboud, C., Simonsen, L., &amp; Chowell, G. (2016). A generalized-growth model to characterize the early ascending phase of infectious disease outbreaks. <em>Epidemics</em>, 15, 27–37.</li>
  <li>Gomes, M. G. M., Ferreira, M. U., Corder, R. M., et al. (2022). Individual variation in susceptibility or exposure to SARS-CoV-2 lowers the herd immunity threshold. <em>J. Theor. Biol.</em>, 540, 111063.</li>
  <li>Novozhilov, A. S. (2008). On the spread of epidemics in a closed heterogeneous population. <em>Math. Biosci.</em>, 215(2), 177–185.</li>
  <li>Dong, E., Du, H., &amp; Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. <em>Lancet Infect. Dis.</em>, 20(5), 533–534.</li>
  <li>Rivers, C. M. (2014–2015). <em>Ebola Outbreak Data Repository</em> (WHO/MOH situation reports). GitHub: <code>cmrivers/ebola</code>.</li>
</ol>
</body>
</html>
"""
    OUT_HTML.write_text(doc, encoding="utf-8")
    print(f"Wrote {OUT_HTML} ({len(doc)} bytes)")


if __name__ == "__main__":
    main()
