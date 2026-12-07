# Uniform Short-Interval Contraction, Sharp Ballot Sparsity, and Natural-Density Almost-Bounded Collatz Orbits in Lean 4

[![Lean 4 Clean-Room Verification](https://github.com/BuraChuhadar/collatz-natural-density/actions/workflows/ci.yml/badge.svg)](https://github.com/BuraChuhadar/collatz-natural-density/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24836747.svg)](https://doi.org/10.5281/zenodo.24836747)

**Author:** Bura Chuhadar (`burachuhadar@gmail.com`)

An independent, completely self-contained, zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**) proving **14 headline theorems** across global natural density, uniform short-interval contraction, and sharp combinatorial ballot sparsity:

1. **Uniform Short-Interval Quasi-Polynomial & Super-Polynomial Collatz Contraction (`v2.0.0`)** — pushing strictly beyond global $[1, X]$ natural-density bounds to **every short interval $(X, X + H]$ uniformly as $X \to \infty$**:
   - For universal constants $C, c > 0$, all $X \in \mathbb{N}$, all $H \ge 1$, and all $B \ge 4$:
     $$\frac{\left|\{n \in (X, X + H] : \forall s \ge 0,\; \mathrm{Collatz}^s(n) \ge (2\lfloor X/H \rfloor + 4) B\}\right|}{H} \;\le\; C \exp\!\bigl(-c (\ln \mathrm{bitLen}(B))^2\bigr),$$
     and purely in `Nat`, for every $A \in \mathbb{N}$ there exists $C_A \ge 1$ such that $(\mathrm{bitLen}\,B)^A \cdot |\{\dots\}| \le C_A H$ uniformly for all $X, H \in \mathbb{N}$ and $B \ge 2$ (including **fixed-width windows at infinity** and **power-short intervals** $(X, X + X^{p/q}]$).
2. **Uniform Short-Interval Sharp $3/2$ Ballot Sparsity & Divergent-Tower Local Gap Law (`v2.0.0`)** — via a zero-calculus **Cubic Hermite Superharmonic Barrier** coupled with Terras's parity-vector bijection:
   - Uniformly for **every** $X \in \mathbb{N}$ ($X \to \infty$) and **every** $H \ge 4$, the counts of standard Collatz global future minima (`IsFutureMin`) and minimal counterexamples (`IsMinimalCounterexample`) inside $(X, X + H]$ satisfy the exact power-saving ballot bound
     $$\left|\{n \in (X, X + H] : \mathrm{IsFutureMin}(n)\}\right|^2 \cdot (\ln H)^3 \;\le\; C \cdot \left(H^{H_2(1/\log_2 3)}\right)^2 \qquad \bigl(H_2(1/\log_2 3) \approx 0.94996\bigr).$$
   - For every divergent Collatz orbit, its strictly increasing future-minima tower $y_0 < y_1 < \dots$ obeys a translation-invariant local gap law $k^2 (\ln(k+1))^3 \le C \bigl((y_{m+k} - y_m)^{H_2(1/\log_2 3)}\bigr)^2$ uniformly across all $m \in \mathbb{N}$ and $k \ge 2$.
3. **Asymptotic Natural Density 1 & Quasi-Polynomial Decay on $[1, X]$ (`v1.0.0`)** — upgrading Terence Tao's logarithmic-density theorem (*Forum of Mathematics, Pi*, 2022; arXiv:1909.03562, Remark 1.16) to asymptotic natural density for every $f(n) \to \infty$, with uniform $C \exp(-c (\ln \mathrm{bitLen}\,B)^2)$ and all-$A$ super-polynomial $O_A((\mathrm{bitLen}\,B)^{-A})$ decay (plus explicit corollaries for $f(n) = \mathrm{bitLen}(n)$ and $\mathrm{bitLen}(\mathrm{bitLen}(n))$).
4. **Universal Collatz Log-to-Natural Density Tauberian Theorem (`v1.0.0`)** — for any predicate $P : \mathbb{N} \to \mathrm{Prop}$ that is doubling-invariant ($P(2n) \iff P(n)$ for $n \ge 1$) and forward-invariant under the Syracuse map ($P(n) \implies P(S(n))$ for odd $n \ge 1$), logarithmic density $0$ implies asymptotic natural density $0$ (in particular, `HasLogDensityZero ↔ HasNatDensityZero` for `¬ ReachesOne` and `DivergesToInf`).

A companion mathematical and formalization paper is included in [`paper/main.tex`](paper/main.tex) ([`paper/main.pdf`](paper/main.pdf)).

> **Scope & Limitations:** This formalization does **not** prove the full Collatz Conjecture. Density-1 and short-interval statistical bounds cannot eliminate zero-density counterexamples such as divergent orbits or nontrivial cycles.

---

## Related Work & Context

In his landmark paper *"Almost all orbits of the Collatz map attain almost bounded values"* ([arXiv:1909.03562](https://arxiv.org/abs/1909.03562); *Forum of Mathematics, Pi*, 2022), Terence Tao proved almost-boundedness in **logarithmic density** and posed the upgrade to **natural density** on $[1, X]$ in Remark 1.16.

In 2026, two independent preprints also addressed Tao's Remark 1.16 on $[1, X]$:
- **Humam Al-Jammas, Alexander Kolpakov, and Yi Den Luo**, *"Ternary Residue Mixing and Natural Density Descent for the Collatz Map"* (August 2026, HAL `hal-05716421`), establishing natural-density descent with super-polynomial decay via paired 2-adic valuation averaging, ternary Fourier bounds, and $\ell^1$ residue mixing, accompanied by Lean scripts checking selected components.
- **Jaan Allikvere** (2026), carrying out Remark 1.16 via sum-conditioned super-polynomial Fourier decay, fine-scale affine mixing, and effective irrationality measures (linear forms in logarithms).

**What this repository contributes beyond global $[1, X]$ natural density:**
- **Uniform short-interval contraction on every $(X, X + H]$ (`v2.0.0`):** Extends quasi-polynomial and super-polynomial Collatz contraction uniformly to arbitrary short intervals $(X, X + H]$ as $X \to \infty$ (via a zero-lower-drift truncated scale-coupled interval functional), plus the uniform power-saving $O(H^{H_2(1/\log_2 3)} / (\ln H)^{3/2})$ short-interval ballot sparsity bound for global future minima and minimal counterexamples.
- **Complete end-to-end, zero-Mathlib machine verification:** Every step — from Peano `Nat` and Bishop regular Cauchy reals (`EReal`) through 3-adic Fourier decay, fixed-shift 3-adic total-variation mixing, short-interval descent, and the cubic Hermite ballot barrier — is formally verified in core Lean 4 with zero external packages, compiling from scratch in ~6 minutes and passing full C++ kernel replay (`Lean.Kernel.Environment.replay`).
- **Elementary, Baker-free proof architecture:** Uses zero linear forms in logarithms, zero renewal theory, zero calculus, and zero Stirling's formula.

---

## Quick Independent Verification (2 Commands)

This repository has **zero external dependencies** (`lake-manifest.json` has `"packages": []`) and uses an official pinned Lean 4 release (`leanprover/lean4:v4.36.0`).

```bash
# 1. Clean-room build from source (46 Lean library files, 89,235 lines, zero warnings)
lake build

# 2. Independent C++ kernel replay of ALL 16,369 constants + axiom audit
lake env lean --run Verify.lean
```

**What `Verify.lean` checks:**
- Confirms `0` non-`Init`/`Std` external modules.
- Confirms `0` custom `axiom` declarations, `0` project `opaque` declarations, and `0` project `unsafe` declarations across all 45 project modules (`16,369` constants).
- Re-typechecks **every constant** in the entire repository from scratch inside a clean Lean-core-only `Kernel.Environment` using `Lean.Kernel.Environment.replay` (the underlying C++ kernel replay API used by `lean4checker`).
- Confirms inside the freshly replayed `Kernel.Environment` that all **14 flagship theorems** in `IndependentAudit` — and all `16,297` kernel project constants repository-wide — depend strictly on Lean's three standard foundational axioms:
  `[Classical.choice, Quot.sound, propext]`
  (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

---

## Human-Auditable Trust Base (`CollatzMoonshot/StatementCheck.lean`)

To confirm that the theorem statements have not been weakened, rendered vacuous, or tied to buggy internal definitions, a referee only needs to read [`CollatzMoonshot/StatementCheck.lean`](CollatzMoonshot/StatementCheck.lean).

All pure-`Nat` statements in `namespace IndependentAudit` are formulated **without referencing a single internal repository definition** in their types, using only elementary core Lean definitions (`collatz`, `iter`, `oddPart`, `syracuse`, `count`, `countInt`, `HasNatDensityZero`, `HasLogDensityZero`, `bitLen`, `IsFutureMin`, `IsMinimalCounterexample`).

### All 14 Verified Flagship Theorems (`IndependentAudit.*`)

| # | Theorem | Statement | Axioms |
| :--- | :--- | :--- | :--- |
| 1 | `tao_natural_density` | $\forall f \to \infty,\; \mathrm{HasNatDensityZero}(\{n : \forall s,\; \mathrm{collatz}^s(n) \ge f(n)\})$ | `[propext, Classical.choice, Quot.sound]` |
| 2 | `superpoly_natural_density` | $\forall A,\; \exists C \ge 1,\; \forall B \ge 2,\; \forall X,\; (\mathrm{bitLen}\,B)^A \cdot \mathrm{count}(\mathrm{Bad}_B, X) \le C \cdot X$ | `[propext, Classical.choice, Quot.sound]` |
| 3 | `bitLen_natural_density_superpoly` | $\forall A,\; \exists C \ge 1,\; \forall X \ge 2,\; (\mathrm{bitLen}(\mathrm{bitLen}\,X))^A \cdot \mathrm{count}(\mathrm{Bad}_{\mathrm{bitLen}}, X) \le C \cdot X$ | `[propext, Classical.choice, Quot.sound]` |
| 4 | `iterated_bitLen_natural_density_superpoly` | $\forall A,\; \exists C \ge 1,\; \forall X \ge 2,\; (\mathrm{bitLen}^3 X)^A \cdot \mathrm{count}(\mathrm{Bad}_{\mathrm{bitLen}^2}, X) \le C \cdot X$ | `[propext, Classical.choice, Quot.sound]` |
| 5 | `tao_log_density` | $\forall f \to \infty,\; \mathrm{HasLogDensityZero}(\{n : \forall s,\; \mathrm{collatz}^s(n) \ge f(n)\})$ | `[propext, Classical.choice, Quot.sound]` |
| 6 | `log_density_zero_implies_nat_density_zero` | Doubling + forward Syracuse invariance $\implies (\mathrm{HasLogDensityZero}\,P \to \mathrm{HasNatDensityZero}\,P)$ | `[propext, Classical.choice, Quot.sound]` |
| 7 | `reachesOne_log_density_iff_nat_density` | $\mathrm{HasLogDensityZero}(\neg \mathrm{ReachesOne}) \iff \mathrm{HasNatDensityZero}(\neg \mathrm{ReachesOne})$ | `[propext, Classical.choice, Quot.sound]` |
| 8 | `quasipoly_natural_density` | $\exists C, c > 0,\; \forall B \ge 4,\; \forall X \ge 1,\; \mathrm{count}(\mathrm{Bad}_B, X) / X \le C \exp(-c (\ln \mathrm{bitLen}\,B)^2)$ | `[propext, Classical.choice, Quot.sound]` |
| 9 | `short_interval_superpoly_contraction` | $\forall A,\; \exists C \ge 1,\; \forall X, H,\; \forall B \ge 2,\; (\mathrm{bitLen}\,B)^A \cdot \mathrm{countInt}(\mathrm{Bad}_{(2\lfloor X/H\rfloor+4)B}, X, X+H) \le C H$ | `[propext, Classical.choice, Quot.sound]` |
| 10 | `power_short_interval_superpoly_contraction` | Power-short $(X, X + H]$ with $H^q \ge X^p$: $(X/H)^q \le X^{q-p}$ and super-polynomial contraction | `[propext, Classical.choice, Quot.sound]` |
| 11 | `short_interval_quasipoly_contraction` | $\exists C, c > 0,\; \forall X,\; \forall H \ge 1,\; \forall B \ge 4,\; \mathrm{countInt}(\mathrm{Bad}_{(2\lfloor X/H\rfloor+4)B}, X, X+H)/H \le C \exp(-c (\ln \mathrm{bitLen}\,B)^2)$ | `[propext, Classical.choice, Quot.sound]` |
| 12 | `short_interval_future_minima_ballot_three_halves` | $\exists C > 0,\; \forall X,\; \forall H \ge 4,\; \mathrm{countInt}(\mathrm{IsFutureMin}, X, X+H)^2 (\ln H)^3 \le C (H^{H_2(1/\log_2 3)})^2$ | `[propext, Classical.choice, Quot.sound]` |
| 13 | `short_interval_minimal_counterexample_ballot_three_halves` | $\exists C > 0,\; \forall X,\; \forall H \ge 4,\; \mathrm{countInt}(\mathrm{IsMinimalCounterexample}, X, X+H)^2 (\ln H)^3 \le C (H^{H_2(1/\log_2 3)})^2$ | `[propext, Classical.choice, Quot.sound]` |
| 14 | `divergent_tower_local_gap_ballot` | Translation-invariant local gap law $k^2 (\ln(k+1))^3 \le C ((y_{m+k} - y_m)^{H_2(1/\log_2 3)})^2$ on every divergent orbit | `[propext, Classical.choice, Quot.sound]` |

---

## Proof Architecture

1. **Core Collatz Mechanics & Constructive Analysis (`ElemReal` / `ElemLog` / `ElemTrig`)**
   - `Basic.lean`, `Syracuse.lean`, `ParityTransducer.lean`, `DensityZero.lean`, `KrasikovLagarias.lean`: standard Collatz, accelerated map $T$, Syracuse map $S$, parity vectors, counting functions, and density definitions.
   - `ElemReal.lean`, `ElemLog.lean`, `ElemTrig.lean`: Bishop regular Cauchy reals (`EReal`), natural logarithm (`eln`), exponential (`eexp`), trigonometric functions, and complex exponentials (`EComplex`).

2. **3-Adic Syracuse Fourier Decay (Quasi-Polynomial & Super-Polynomial)**
   - `SyracuseMixing.lean`, `TiltedSyracuseEnergy.lean`, `GreenFunctionSyracuseEnergy.lean`, `SyracuseEntropyCore.lean`, `SyracuseEntropyVanishing.lean`, `FixedShiftSyracuseShell.lean`, `BlockInjectivityTaoBridge.lean`, `FrostmanFourierDecay.lean`, `ArchimedeanSyracuseDiscrepancy.lean`, `DeterministicSyracuseEquidistribution.lean`, `JointSyracuseEquidistribution.lean`, `SyracuseFourierDecay.lean`, `SyracuseCyclicIIR.lean`, `SuperpolyFourierCore.lean`, `SuperpolySyracuseFourier.lean`, `SuperpolyTiltedCore.lean`, `SuperpolyTiltedAndFixedShift.lean`, `CriticalTiltedSyracuseFourier.lean`, `AdelicSyracuseMixingAndL32Bridge.lean`.

3. **Height-Truncated 2-Adic Injectivity Pigeonhole $\implies$ Log Density 1 (Tao 2022)**
   - `LiftedTiltedSyracuseAndCLTTaoBridge.lean`, `LogDensityTransport.lean`, `BeyondKorecNaturalDensity.lean`, `OrbitEnvelopeAndExcursionLLN.lean`, `PureTvTaoBridge.lean`, `UnconditionalAlmostBoundedOrbits.lean`.

4. **Fixed-Shift 3-Adic TV Mixing + Binary-String Renewal $\implies$ Natural Density 1 & Tauberian Transfer**
   - `FixedShiftTotalVariation.lean`, `SubpolyDensityAndPhaseTransition.lean`, `ArbitraryCycleAndSpectralDichotomy.lean`, `UnconditionalNaturalDensityOrbits.lean`.

5. **Scale-Coupled Fixed-Shift Functional $\implies$ Global & Uniform Short-Interval Quasi-Polynomial Contraction**
   - `SuperpolyNaturalDensityOrbits.lean`: global scale-coupled functional `syrNatDens` + $2^{2^j}$ geometric descent.
   - `SuperpolyShortIntervalOrbits.lean`: truncated zero-lower-drift interval functional `syrShortNatDens` (aspect ratio $Z_{\mathrm{hi}}/W$ never increases along descent!) + zero-remainder dyadic odd-part decomposition on $(X, X + H]$.

6. **Zero-Calculus Cubic Hermite Ballot Barrier $\implies$ Uniform Short-Interval Power-Saving Future-Minima Sparsity**
   - `UnifiedCycleAndDivergenceRigidity.lean`, `DivergentOrbitSturmianEscape.lean`, `DistinctnessCycleLawAndFutureMinimaDensity.lean`, `BallotMartingaleFutureMinima.lean`, `ShortIntervalBallotAndDivergentGaps.lean`: algebraic cubic Hermite barrier $f(w) = \mathrm{clamp}_{[0,1]}(\frac{3}{2}w - \frac{1}{2}w^3)$ simultaneously superharmonic for forward and time-reversed Collatz ballot walks + 3-block Terras parity-vector transfer + translation-invariant divergent-tower local gap law.

---

## Verification Summary & Provenance

- **Toolchain:** `leanprover/lean4:v4.36.0` (official `elan` release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **External dependencies:** None (`lake-manifest.json` has `"packages": []`)
- **Source footprint (`v2.0.0`):** 46 `.lean` library files (`45` in `CollatzMoonshot/` + `CollatzMoonshot.lean`), `89,235` lines total
- **Static hygiene audit (outside comments across all 46 library files):**
  - `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `@[extern]`, `0` `@[csimp]`, `0` `partial def`, `0` `opaque`, `0` `set_option`, `0` `import Lean`, `0` `elab`/`macro`/`syntax`/`initialize`
- **Cold clean-room build & kernel replay timings (`v2.0.0`, Windows workstation, zero cached `.lake` artifacts):**
  - `lake build` (94 jobs, zero errors, zero warnings): **368.0 s (~6.1 min)**
  - `lake env lean --run Verify.lean` (full-repository C++ `Lean.Kernel.Environment.replay` of all `16,369` constants / `16,297` kernel constants + full axiom audit of all 14 headline theorems): **345.2 s (~5.8 min; 253.8 s in kernel replay)** — `=== ALL CHECKS PASSED ===` (exit code `0`)
- **CI:** [`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs cold `lake build` and `lake env lean --run Verify.lean` from scratch on Ubuntu.
- **Provenance / AI-Assisted Formalization:** This Lean 4 formalization was developed with substantial LLM / agentic AI assistance. Because every proof term is checked mechanically by the unmodified Lean 4.36.0 C++ kernel (`Lean.Kernel.Environment.replay`) against the minimal core-`Nat` trust base in [`StatementCheck.lean`](CollatzMoonshot/StatementCheck.lean), correctness depends solely on Lean's kernel and the human-auditable theorem statements rather than on trust in the authoring process.

---

## References & License

- Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum of Mathematics, Pi **10** (2022), e12, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562).
- Humam Al-Jammas, Alexander Kolpakov, and Yi Den Luo, *Ternary Residue Mixing and Natural Density Descent for the Collatz Map*, HAL preprint `hal-05716421` (August 2026).
- Jaan Allikvere, preprint on natural-density Collatz descent and sum-conditioned Fourier decay addressing Tao's Remark 1.16 (2026).

Released under the [Apache 2.0 License](LICENSE).
