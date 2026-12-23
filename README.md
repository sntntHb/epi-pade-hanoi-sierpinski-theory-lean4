# Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET): Lean 4 Formalization & Open-Data Validation

[![Verify Lean 4](https://github.com/sntntHb/epi-pade-hanoi-sierpinski-theory-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/epi-pade-hanoi-sierpinski-theory-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25567292.svg)](https://doi.org/10.5281/zenodo.25567292)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

A unified mathematical epidemiology framework synthesizing two prior machine-checked Lean 4 theorem suites:
1. **`effective-pade-baker-lean4`** ([DOI: 10.5281/zenodo.24786370](https://doi.org/10.5281/zenodo.24786370)) — effective $(n, n)$-Padé rational approximation, multi-scale exponential-gap uniqueness, and covering-system density barriers;
2. **`form-20490-hanoi-sierpinski`** ([Concept DOI: 10.5281/zenodo.24711642](https://doi.org/10.5281/zenodo.24711642)) — hierarchical Sierpiński ($S_p^n$) vs. Hanoi ($H_p^n$) transit, domination, and sentinel metric-dimension theorems;

paired with reproducible empirical validation against three public real-world epidemiological datasets (**JHU CSSE Global COVID-19**, **JHU CSSE 3,342-County US COVID-19**, and **WHO/Rivers 2014–2015 West Africa Ebola**).

---

## Key Formal Results (`PadeHanoiSierpinskiEpidemiology.lean`)

- **Standalone Lean 4.36.0 (`Init`-only):** `2,593` lines, `222` theorems, `61` definitions, **`699` audited declarations**, `0` errors, `0` warnings, `0` forbidden tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Part I — Effective $(n, n)$-Padé Rational HIT Envelopes:** Proves the exact Wronskian identity $P_1 Q_2 - P_2 Q_1 = 2\nu(1-\nu^2)(1-w)^3 > 0$, the exact 5th-power dual gap identity, the 5-step strict nesting chain $0 < p_c^{(1),-} < p_c^{(2),-} < p_c^{(2),+} < p_c^{(1),+} < 1 - 1/R_0$, and algebraic power soundness for $\nu \in \{1/2, 1/3, 2/3\}$.
- **Part II — Multi-Scale Variant Competition:** Proves strict ratio monotonicity, irreversible unique takeover under $R_A < R_B$, and proportional resonance-ray invariance.
- **Part III — Covering-System Surveillance Budget Barrier:** Proves in pure core Lean 4 that eliminating blind-spot days across periodic testing cohorts requires aggregate sampling rate $\sum 1/m_i \ge 1$, with Erdős's 5-cohort schedule certified as a sharpness witness.
- **Part IV — Hanoi–Sierpiński Mobility Paradox:** Proves simultaneously that cross-hierarchy shortcuts collapse outbreak transit ($\Phi_4(n) < 2^n - 1$ for $n \ge 4$; $4\Phi_4(n) \le 2^n - 1$ for $n \ge 7$), shrink connected containment backbones ($p+1 < 2p-2$), lower Nagura hub density ($6/(5np) < 1/(p+1)$), and preserve linear-in-$p$ sentinel localization.
- **Part V — Unified PHS-GEM Right-Skewed Peak Theorem & 5 `RatQ` Witnesses:** Proves $C_{\mathrm{peak}}/K = q\nu/(q\nu+1) < 1/2$ for $dC/dt = r C^q (1-C/K)^{1/\nu}$ whenever $0 < q\nu < 1$, plus 5 concrete rational pathogen/spatial witnesses.

## Key Real Open-Data Findings (`scripts/validate_open_data.py`)

- **US County Planar $S_4^n$ Frontier:** Active US counties ($\ge 10$ cases) follow $q = \mathbf{0.5059}$ ($d_f = 2.024 \approx \log_2 4$), with **$R^2_{\mathrm{GGM}} = 0.9916$** vs. exponential **$R^2_{\mathrm{Exp}} = 0.0457$**.
- **Hierarchical Aggregation Shift:** Median $q$ jumps from `0.5879` (102 large US counties) and `0.5675` (40 US states, `40/40 < 1`) to **`0.8067`** (US national aggregate), reflecting cross-state Hanoi shortcut superposition.
- **Core–Periphery Arrival Gap ($\mathrm{rad} < \mathrm{diam}$):** Across `2,813` US counties, $r(\log\text{size}, \text{arrival day}) = \mathbf{-0.7990}$ with a **51.0-day gap** between top-10% urban hubs (median Day 58) and bottom-50% peripheral counties (median Day 109).
- **Global First Waves & Ebola 2014:** PHS-GEM beats homogeneous SIR across 12 COVID-19 countries ($\Delta\mathrm{AIC} = +28.3$ to $+426.6$; Germany $R^2 = 0.9948$, Italy $0.9900$, UK $0.9873$, US $0.9581$) and all three 2014 Ebola countries show $q \in [0.693, 0.819] < 1$.

## Scope, Empirical Discrepancies & Limitations

This repository is a **mathematical epidemiology theory formalization and open-data empirical validation study**, NOT a claim of resolving empirical epidemiology by formal logic alone. Real open data show honest caveats documented in [`paper/PAPER.md`](paper/PAPER.md): Japan's near-exponential early wave ($q = 0.9902$), NPI–heterogeneity confounding in South Korea/Australia/Japan, incomplete-wave $\beta$ unidentifiability in Brazil/India/Sweden, and France's retrospective batch-reporting peak distortion ($C_{\mathrm{peak}}/K = 0.5856$).

## Reproducible Verification

```bash
lean PadeHanoiSierpinskiEpidemiology.lean
python3 verify_all.py
python3 scripts/validate_open_data.py
python3 scripts/generate_figures.py
```

## Paper & Figures

- Full manuscript: [`paper/PAPER.md`](paper/PAPER.md) | [`paper/manuscript.tex`](paper/manuscript.tex) | [`paper/manuscript.pdf`](paper/manuscript.pdf)
- Vector figures: [`figures/fig1_pade_hit_envelopes.svg`](figures/fig1_pade_hit_envelopes.svg), [`figures/fig2_us_hierarchy_sierpinski_hanoi.svg`](figures/fig2_us_hierarchy_sierpinski_hanoi.svg), [`figures/fig3_global_waves_phs_vs_sir.svg`](figures/fig3_global_waves_phs_vs_sir.svg), [`figures/fig4_mobility_paradox_covering.svg`](figures/fig4_mobility_paradox_covering.svg)

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25567292`](https://doi.org/10.5281/zenodo.25567292)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25567291`](https://doi.org/10.5281/zenodo.25567291)
