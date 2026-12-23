# Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET): Lean 4 Formalization and Multi-Scale Open-Data Empirical Validation

**Author:** Keito Takeyama  
**Date:** December 23, 2026  
**Repository:** [https://github.com/sntntHb/epi-pade-hanoi-sierpinski-theory-lean4](https://github.com/sntntHb/epi-pade-hanoi-sierpinski-theory-lean4)  
**Toolchain:** Lean 4.36.0 (`Init`-only, 2,593 lines, 222 theorems, 61 definitions, 699 audited declarations, 0 errors, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only)

---

## Abstract

Classical homogeneous compartmental models (SIR/SEIR) predict pure exponential early outbreak growth ($dC/dt = r C$), symmetric logistic wave peaks ($C_{\mathrm{peak}}/K = 1/2$), and high homogeneous herd-immunity thresholds ($p_c^{\mathrm{hom}} = 1 - R_0^{-1}$). Real epidemics systematically violate all three predictions, exhibiting sub-exponential early growth, right-skewed incidence waves, and strong core–periphery spatial arrival asymmetries.

We establish **Padé–Hanoi–Sierpiński Hierarchical Epidemic Theory (PHSET)** by synthesizing two prior machine-checked mathematical formalization suites:
1. **Effective $(n, n)$-Padé Rational Approximation, Valuation-Cone Uniqueness, and Covering-System Barriers** from [`effective-pade-baker-lean4`](https://github.com/sntntHb/effective-pade-baker-lean4) (DOI: `10.5281/zenodo.24786370`); and
2. **Hierarchical Sierpiński ($S_p^n$) vs. Hanoi ($H_p^n$) Transit, Domination, and Sentinel Metric-Dimension Theorems** from [`form-20490-hanoi-sierpinski`](https://github.com/sntntHb/form-20490-hanoi-sierpinski) (Concept DOI: `10.5281/zenodo.24711642`).

Over any ordered field (`PadeEpidemicField K`), we formally prove in standalone Lean 4.36.0: (i) the exact `(1, 1)`-to-`(2, 2)` Padé Wronskian identity $P_1 Q_2 - P_2 Q_1 = 2\nu(1-\nu^2)(1-w)^3$, yielding a 5-step strictly nested two-sided rational bracket $0 < p_c^{(1),-} < p_c^{(2),-} < p_c^{(2),+} < p_c^{(1),+} < 1 - R_0^{-1}$ for heterogeneous-susceptibility herd immunity $p_c(\nu, R_0) = 1 - R_0^{-\nu}$ with certified algebraic power soundness; (ii) irreversible unique variant takeover under strict slope separation and resonance-ray invariance; (iii) a pure-core covering-system surveillance budget theorem proving zero blind-spot days requires aggregate sampling rate $\sum 1/m_i \ge 1$; (iv) the **Hanoi–Sierpiński Mobility Paradox**, proving that cross-hierarchy shortcuts simultaneously collapse worst-case outbreak transit ($\Phi_4(n) < 2^n - 1$ for $n \ge 4$, $4\Phi_4(n) \le 2^n - 1$ for $n \ge 7$) while reducing connected containment backbones ($p+1 < 2p-2$) and asymptotic intervention-hub density ($6/(5np) < 1/(p+1)$); and (v) the unified **PHS-GEM Right-Skewed Peak Burden Theorem** showing $C_{\mathrm{peak}}/K = q\nu/(q\nu+1) < 1/2$ for $dC/dt = r C^q (1 - C/K)^{1/\nu}$.

We test PHSET's falsifiable predictions against three public real-world open datasets: **JHU CSSE Global COVID-19** (12 countries), **JHU CSSE US County-Level COVID-19** (3,342 counties across 50 states), and **WHO/Rivers 2014–2015 West Africa Ebola**. Real open data strongly corroborate the US county planar $S_4^n$ colonization frontier ($q = 0.5059, R^2 = 0.9916$ vs. exponential $R^2 = 0.0457$), the multi-scale hierarchical aggregation jump from counties/states ($q \approx 0.57$–$0.59$) to the US national level ($q = 0.8067$), a 51-day core–periphery arrival gap ($r = -0.799$ across 2,813 counties), and massive full-wave PHS-GEM improvements over homogeneous SIR ($\Delta\mathrm{AIC} = +80.8$ to $+426.6$). We also report honest empirical discrepancies, including Japan's near-exponential early wave ($q = 0.9902$), France's reporting-batch peak distortion, incomplete-wave $\beta$ unidentifiability (Brazil, India, Sweden), and NPI–heterogeneity confounding (South Korea, Australia).

---

## 1. Mathematical Foundations and Ancestor Synthesis

PHSET bridges two distinct mathematical domains that were previously formalized independently in Lean 4:

| Ancestor Formalization | Core Mathematical Object | Epidemiological Translation in PHSET |
| :--- | :--- | :--- |
| `effective-pade-baker-lean4` (`EffectivePadeBaker2Var.lean`) | Explicit $(n, n)$-Padé polynomials $P_n(\nu, w), Q_n(\nu, w)$ and Wronskian non-vanishing for $w^\nu = (1-z)^\nu$ | Two-sided certified rational envelopes for heterogeneous herd immunity $p_c(\nu, R_0) = 1 - R_0^{-\nu}$ ($\nu = 1/(1+\mathrm{CV}^2)$) |
| `effective-pade-baker-lean4` (`BennettPillaiConeComplete.lean`) | Multi-scale exponential gaps $a R_A^t - b R_B^t$, strict slope separation, and proportional resonance cones | Unique irreversible variant takeover time and resonance-ray ratio invariance |
| `effective-pade-baker-lean4` (`ErdosStructuralBarriers.lean`) | Covering-system reciprocal-sum lower bound $\sum 1/m_i \ge 1$ | Zero-blind-spot periodic multi-cohort surveillance budget lower bound |
| `form-20490-hanoi-sierpinski` (`Proof.lean`, v1–v55) | Sierpiński $S_p^n$ ($\mathrm{diam}=2^n-1$, $d_f=\log_2 p$) vs. Hanoi $H_p^n$ (Frame–Stewart $\Phi_4(n)$, Nagura $6/(5n)$ domination, $\mathrm{rad}<\mathrm{diam}$, $\dim=\Theta_n(p)$) | Fractal sub-exponential growth $q = 1 - 1/d_f$, hierarchical County $\to$ State $\to$ Nation shortcut shift, core–periphery arrival asymmetry, and the Mobility Paradox |

---

## 2. Formal Theorems (Machine-Checked in `PadeHanoiSierpinskiEpidemiology.lean`)

All 222 theorems are proved in standalone Lean 4.36.0 (`Init`-only) over an arbitrary ordered field `PadeEpidemicField K` and exact rationals `RatQ`.

### 2.1 Effective $(n, n)$-Padé Rational Envelopes for Heterogeneous Herd Immunity
For Gamma-distributed susceptibility with coefficient of variation $\mathrm{CV} > 0$, let $\nu = (1 + \mathrm{CV}^2)^{-1} \in (0, 1)$ and $w = R_0^{-1} \in (0, 1)$. The heterogeneous herd-immunity threshold is $p_c(\nu, R_0) = 1 - w^\nu$ (Novozhilov 2008; Gomes et al. 2022). Define the denominator-cleared Padé polynomials:
$$P_1(\nu, w) = (1 - \nu) + (1 + \nu) w, \qquad Q_1(\nu, w) = (1 + \nu) + (1 - \nu) w,$$
$$P_2(\nu, w) = (2-\nu)(1-\nu) + 2(2+\nu)(2-\nu)w + (2+\nu)(1+\nu)w^2,$$
$$Q_2(\nu, w) = (2+\nu)(1+\nu) + 2(2+\nu)(2-\nu)w + (2-\nu)(1-\nu)w^2.$$

- **Theorem 1 (`pade_wronskian_12_exact` & `pade_wronskian_12_pos`):** Over any ordered field $K$,
  $$P_1(\nu, w) Q_2(\nu, w) - P_2(\nu, w) Q_1(\nu, w) = 2\nu(1-\nu)(1+\nu)(1-w)^3 > 0.$$
- **Theorem 2 (`hitPade_strict_nesting` & `hitPadeWidth2_lt_hitPadeWidth1`):** Defining $p_c^{(n),-}(\nu, w) = 1 - P_n(\nu, w)/Q_n(\nu, w)$ and dual upper bound $p_c^{(n),+}(\nu, w) = 1 - w Q_n(1-\nu, w)/P_n(1-\nu, w)$, we prove the exact 5-step strict nesting chain:
  $$0 < p_c^{(1),-}(\nu, w) < p_c^{(2),-}(\nu, w) < p_c^{(2),+}(\nu, w) < p_c^{(1),+}(\nu, w) < 1 - w = p_c^{\mathrm{hom}}(R_0),$$
  anchored by the exact 5th-power dual gap identity (`pade2_bracket_gap_pos`):
  $$P_2(\nu, w) P_2(1-\nu, w) - w Q_2(1-\nu, w) Q_2(\nu, w) = (1-w)^5 \nu(1-\nu)(1+\nu)(2-\nu) > 0.$$
- **Theorem 3 (`pade1_sound_sqrt`, `pade2_sound_sqrt`, `pade1_sound_cbrt`, `pade1_sound_twothirds`):** Purely algebraic power identities (zero real analysis) certifying enclosure of $w^{1/2}, w^{1/3}, w^{2/3}$, e.g. $(1 + 10w + 5w^2)^2 - w(5 + 10w + w^2)^2 = (1 - w)^5 > 0$.

![Figure 1: Certified Padé Rational Envelopes for Heterogeneous Herd Immunity](../figures/fig1_pade_hit_envelopes.svg)

### 2.2 Multi-Scale Variant Competition & Covering-System Surveillance
- **Theorem 4 (`variant_ratio_strict_mono`, `variant_takeover_irreversible`, `variant_exact_tie_unique`, `variant_resonance_ray_invariant`):** For discrete-generation trajectories $I_A(t) = a R_A^t$ and $I_B(t) = b R_B^t$ with $0 < R_A < R_B$, the ratio $I_B(t)/I_A(t)$ is strictly increasing, an exact tie occurs at most once, and takeover is irreversible. Along the proportional resonance ray $R_A^w = R_B^u$, $I_B(ku)/I_A(kw) = b/a$ is invariant.
- **Theorem 5 (`surveillance_covering_rate_ge_one`, `surveillance_subbudget_has_blindspot`, `surveillance_erdos5_is_covering`):** Any finite periodic multi-cohort surveillance schedule $S = \{(a_i, m_i)\}$ achieving zero blind-spot days satisfies $\sum 1/m_i \ge 1$; any schedule with aggregate rate $< 1$ necessarily leaves an uncovered blind-spot day. Erdős's 5-cohort schedule `[(0,2),(0,3),(1,4),(5,6),(7,12)]` is machine-certified as a zero-blind-spot covering with budget $4/3$.

### 2.3 Hanoi–Sierpiński Mobility Paradox & Unified PHS-GEM Peak Skewness
- **Theorem 6 (`hanoi4_transit_strictly_lt_sierp`, `hanoi4_transit_quarter_sierp`, `mobility_paradox_master`):** Transitioning from a rigid hierarchical Sierpiński contact network $S_p^n$ ($\mathrm{diam} = 2^n - 1$, fractal dimension $d_f = \log_2 p$, GGM exponent $q = 1 - 1/d_f$) to a shortcut-coupled Hanoi network $H_p^n$ simultaneously:
  1. Collapses worst-case outbreak transit ($\Phi_4(n) < 2^n - 1$ for all $n \ge 4$, and $4\Phi_4(n) \le 2^n - 1$ for all $n \ge 7$);
  2. Reduces the connected containment backbone from $2p - 2$ to $p + 1$ ($p \ge 4$);
  3. Lowers asymptotic intervention-hub density via Nagura's $6/(5n)$ bound ($6(p+1) < 5np$ for $p \ge 5, n \ge 2$); and
  4. Keeps sentinel source-localization sensors linear in $p$ ($\dim(H_p^3) \le 9(p-1)+1 < p^3$ for $p \ge 10$).
- **Theorem 7 (`phsPeakFraction_critical_iff`, `phsPeakFraction_lt_half`):** For the unified **PHS-GEM** equation
  $$\frac{dC}{dt} = r\, C^q \left(1 - \frac{C}{K}\right)^{1/\nu},$$
  peak incidence occurs at the exact algebraic fraction
  $$\frac{C_{\mathrm{peak}}}{K} = \frac{q\nu}{q\nu + 1}.$$
  For homogeneous logistic/SIR ($q = \nu = 1$), $C_{\mathrm{peak}}/K = 1/2$. Whenever fractal deceleration or susceptibility heterogeneity is present ($0 < q\nu < 1$), $C_{\mathrm{peak}}/K < 1/2$, proving strict right-skewness.

---

## 3. Multi-Scale Empirical Validation on Real Open Epidemiological Data

All empirical results are reproduced by `scripts/validate_open_data.py` from three publicly verifiable datasets:
- **JHU CSSE Global COVID-19 Confirmed** (`1,819,904` bytes, SHA-256 `e6234a59eec4359d...`, 289 series)
- **JHU CSSE US County-Level COVID-19 Confirmed** (`17,801,222` bytes, SHA-256 `e8fe5837b1a7ce09...`, 3,342 county series)
- **WHO / Rivers West Africa Ebola 2014–2015** (`5,674` bytes, SHA-256 `fda0a9972ec3bc82...`, 122 rows)

### 3.1 Padé $(1, 1)$ & $(2, 2)$ Rational HIT Envelopes Across Pathogens

| Pathogen Scenario | $R_0$ | $\nu$ | Homog. $1 - 1/R_0$ | Exact $1 - R_0^{-\nu}$ | $(1,1)$-Padé Bracket | $(2,2)$-Padé Bracket | $(2,2)$ Width |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Seasonal Influenza | 1.5 | 0.500 | 0.3333 | 0.183503 | `[0.181818, 0.185185]` | `[0.183486, 0.183521]` | **0.000034** |
| Ebola (West Africa 2014) | 2.0 | 0.500 | 0.5000 | 0.292893 | `[0.285714, 0.300000]` | `[0.292683, 0.293103]` | **0.000421** |
| SARS-CoV-2 WT ($\mathrm{CV}=1$) | 3.0 | 0.500 | 0.6667 | 0.422650 | `[0.400000, 0.444444]` | `[0.421053, 0.424242]` | **0.003190** |
| SARS-CoV-2 WT ($\mathrm{CV}=\sqrt{2}$) | 3.0 | 0.333 | 0.6667 | 0.306639 | `[0.285714, 0.333333]` | `[0.305085, 0.308458]` | **0.003373** |
| SARS-CoV-2 Alpha/Delta | 5.0 | 0.500 | 0.8000 | 0.552786 | `[0.500000, 0.600000]` | `[0.545455, 0.560000]` | **0.014545** |
| Measles ($\mathrm{CV}=1/\sqrt{2}$) | 12.0 | 0.667 | 0.9167 | 0.809214 | `[0.721311, 0.851190]` | `[0.788120, 0.823729]` | **0.035609** |

### 3.2 Hierarchical Spatial Scaling on 3,342 US Counties (Sierpiński $S_4^n$ vs. Hanoi $H_p^n$)

1. **Planar Sierpiński $S_4^n$ Colonization Frontier:** The number of US counties reaching $\ge 10$ confirmed cases during Spring 2020 obeys $q = \mathbf{0.5059}$ ($d_f = 2.024 \approx \log_2 4 = 2.000$, `ggmExponent_planar_S4`), achieving **$R^2_{\mathrm{GGM}} = 0.9916$** versus **$R^2_{\mathrm{Exp}} = 0.0457$** for exponential growth!
2. **Multi-Scale Aggregation Shift (Local Fractal $\to$ National Hanoi Shortcuts):**
   - **102 Large US Counties:** median $q = \mathbf{0.5879}$ (IQR $0.4731$–$0.7442$; `96/102` have $q < 1$).
   - **40 US States:** median $q = \mathbf{0.5675}$ (IQR $0.4637$–$0.6905$; `40/40 = 100%` have $q < 1$).
   - **US National Aggregate:** **$q = \mathbf{0.8067}$** ($R^2 = 0.9788$ vs. $0.9226$ Exp) — demonstrating how cross-state mobility shortcuts ($H_p^n$) superimpose parallel state waves and elevate the national exponent toward $1$.
3. **Core–Periphery Arrival Asymmetry ($\mathrm{rad}(H_p^n) < \mathrm{diam}(H_p^n)$):** Across **$n = 2,813$ US counties**, Pearson $r(\log\text{size}, \text{arrival day}) = \mathbf{-0.7990}$. Top-10% urban hub counties reached $\ge 10$ cases at median **Day 58.0** vs. **Day 109.0** for the bottom-50% peripheral counties (**51.0-day core–periphery gap**).

![Figure 2: US 3,342-County Hierarchical Spatial Scaling and Core-Periphery Asymmetry](../figures/fig2_us_hierarchy_sierpinski_hanoi.svg)

### 3.3 Global COVID-19 First Waves & 2014–2015 West Africa Ebola

- **Early 45-day Sub-Exponential Growth:** Across 12 COVID-19 nations, `12/12` had $q < 1$ (median $q = 0.6622$, e.g. Brazil $q = 0.6806, R^2 = 0.9884, \Delta\mathrm{AIC} = +123.39$; Sweden without hard lockdown $q = 0.5869, R^2 = 0.9262, \Delta\mathrm{AIC} = +81.02$; Italy $q = 0.6070, R^2 = 0.9277, \Delta\mathrm{AIC} = +75.80$). Across 2014–2015 West Africa Ebola, all three epidemic countries also showed $q < 1$: Guinea ($q = 0.6931$), Liberia ($q = 0.7912, R^2 = 0.7050$), Sierra Leone ($q = 0.8190$).
- **Full 110-day First-Wave PHS-GEM vs. Homogeneous SIR ($q = 1, \nu = 1$):**

| Country | $q$ | $\beta = 1/\nu$ | $\nu$ | $R^2_{\mathrm{PHS}}$ | $R^2_{\mathrm{SIR}}$ | $\Delta\mathrm{AIC}$ | Obs. $C_{\mathrm{peak}}/K$ | Pred. $q\nu/(q\nu+1)$ | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| Germany | 0.963 | 2.36 | 0.423 | **0.9948** | 0.6604 | **+426.6** | 0.3429 | 0.2895 | Well-identified |
| Italy | 0.800 | 1.40 | 0.713 | **0.9900** | 0.7402 | **+331.6** | 0.2588 | 0.3630 | Well-identified |
| UK | 0.795 | 1.59 | 0.631 | **0.9873** | 0.7346 | **+309.1** | 0.3997 | 0.3340 | Well-identified |
| US | 0.745 | 3.21 | 0.312 | **0.9581** | 0.6373 | **+218.2** | 0.0948 | 0.1883 | Well-identified |
| Spain | 0.868 | 2.07 | 0.483 | **0.8795** | 0.5045 | **+141.7** | 0.2725 | 0.2955 | Well-identified |
| France | 0.888 | 2.16 | 0.462 | **0.7349** | 0.3756 | **+80.8** | 0.5856 | 0.2911 | Batch-report distortion |
| Japan | 1.171 | 1.27 | 0.787 | 0.9061 | 0.8716 | +28.3 | 0.4311 | 0.4797 | NPI-confounded |
| S. Korea | 1.051 | 5.03 | 0.199 | 0.7287 | 0.3152 | +91.4 | 0.2277 | 0.1729 | NPI-confounded |
| Australia | 1.062 | 2.59 | 0.386 | 0.8062 | 0.3865 | +114.7 | 0.3780 | 0.2904 | NPI-confounded |
| Sweden | 0.481 | 0.22 | 4.451 | 0.8863 | 0.3662 | +172.9 | 0.4481 | 0.6818 | Incomplete wave |
| Brazil | 0.750 | 0.11 | 9.441 | 0.9939 | 0.9363 | +238.1 | 0.8527 | 0.8762 | Incomplete wave |

![Figure 3: Full First-Wave Validation PHS-GEM vs Homogeneous SIR](../figures/fig3_global_waves_phs_vs_sir.svg)

![Figure 4: Hanoi-Sierpinski Mobility Paradox and Weekday Reporting Profile](../figures/fig4_mobility_paradox_covering.svg)

---

## 4. Scope, Empirical Discrepancies, and Limitations

In accordance with rigorous scientific reporting standards, we explicitly separate what is **formally proved** from what is **empirically observed**, and highlight four important discrepancies found in the real open data:

1. **Formal vs. Empirical Scope:** Lean 4.36.0 formally certifies the mathematical theorems of the deterministic PHSET model (`PadeHanoiSierpinskiEpidemiology.lean`), NOT that real-world human societies are exact Sierpiński/Hanoi graphs or Gamma-distributed susceptibility pools.
2. **Near-Exponential Early-Wave Exception (Japan):** In the 45-day early window, Japan exhibited $q = 0.9902$ ($\Delta\mathrm{AIC} = -1.96$), indistinguishable from pure exponential growth ($q = 1$). Sub-exponential growth is therefore a strong empirical regularity on spatially extended outbreaks, NOT an exceptionless law.
3. **NPI–Heterogeneity Identifiability Confounding (South Korea, Australia, Japan):** Rapid non-pharmaceutical interventions (border closures, aggressive contact tracing, lockdowns) sharply brake incidence and produce large fitted $\beta = 1/\nu$ (e.g. South Korea $\beta = 5.03$), which is statistically confounded with intrinsic biological susceptibility heterogeneity ($\mathrm{CV}^2 = \beta - 1$). PHSET's $\beta$ parameter from aggregate case curves must therefore be interpreted as an *effective composite braking exponent* combining heterogeneity and behavioral/policy response.
4. **Incomplete-Wave Unidentifiability & Reporting Artifacts (Brazil, India, Sweden, France, Weekend Dips):** When an epidemic wave has not finished descending within the fitting window (Brazil, India, Sweden), $K$ and $\beta$ are jointly unidentifiable (yielding unphysical $\beta < 0.3$). France's observed $C_{\mathrm{peak}}/K = 0.5856 > 0.50$ reflects an April 2020 retrospective nursing-home batch addition in JHU data. Finally, empirical JHU weekend-to-weekday reporting ratios (UK `0.755`, US `0.898`) confirm real-world periodic surveillance gaps, illustrating the operational relevance of our covering-system bound $\sum 1/m_i \ge 1$.

---

## 5. References

1. Takeyama, K. (2026). *Effective 2-Variable Padé–Baker Lower Bounds and Non-Coprime / Asymmetric-Valuation Bennett–Pillai Infinite Families in Lean 4*. Zenodo. DOI: `10.5281/zenodo.24786370`.
2. Takeyama, K. (2026). *Form-20490: Hanoi–Sierpiński Graph Invariants, Frame–Stewart Optimality, Metric Dimension, and Domination in Lean 4*. Zenodo. Concept DOI: `10.5281/zenodo.24711642`.
3. Viboud, C., Simonsen, L., & Chowell, G. (2016). A generalized-growth model to characterize the early ascending phase of infectious disease outbreaks. *Epidemics*, 15, 27–37.
4. Gomes, M. G. M., Ferreira, M. U., Corder, R. M., et al. (2022). Individual variation in susceptibility or exposure to SARS-CoV-2 lowers the herd immunity threshold. *Journal of Theoretical Biology*, 540, 111063.
5. Novozhilov, A. S. (2008). On the spread of epidemics in a closed heterogeneous population. *Mathematical Biosciences*, 215(2), 177–185.
6. Dong, E., Du, H., & Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. *The Lancet Infectious Diseases*, 20(5), 533–534.
7. Rivers, C. M. (2014–2015). *Ebola Outbreak Data Repository* (WHO/MOH situation reports). GitHub: `cmrivers/ebola`.
