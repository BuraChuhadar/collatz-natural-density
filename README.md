# Unconditional Natural-Density Almost-Bounded Collatz Orbits in Lean 4

[![Lean 4 Clean-Room Verification](https://github.com/BuraChuhadar/collatz-natural-density/actions/workflows/ci.yml/badge.svg)](https://github.com/BuraChuhadar/collatz-natural-density/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24836748.svg)](https://doi.org/10.5281/zenodo.24836748)

**Author:** Bura Chuhadar (`burachuhadar@gmail.com`)

An independent, completely self-contained, zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**) proving:

1. **Asymptotic Natural Density 1 for Almost-Bounded Collatz Orbits** — upgrading Terence Tao's logarithmic-density theorem (*Forum of Mathematics, Pi*, 2022; arXiv:1909.03562, Remark 1.16) to **asymptotic natural density**: for every function $f : \mathbb{N} \to \mathbb{N}$ with $f(n) \to \infty$,
   $$\lim_{X \to \infty} \frac{\left|\{1 \le n \le X : \forall s \ge 0,\; \mathrm{Collatz}^s(n) \ge f(n)\}\right|}{X} = 0.$$
2. **Uniform Quasi-Polynomial and Super-Polynomial Natural-Density Decay** — for every $A \in \mathbb{N}$, there exists $C_A \ge 1$ such that for all $B \ge 2$ and all $X \in \mathbb{N}$,
   $$(\lfloor \log_2 B \rfloor + 1)^A \cdot \left|\{1 \le n \le X : \forall s \ge 0,\; \mathrm{Collatz}^s(n) \ge B\}\right| \le C_A \cdot X,$$
   derived from a uniform quasi-polynomial bound $C \exp(-c (\ln \mathrm{bitLen}(B))^2)$ (with explicit corollaries for $f(n) = \mathrm{bitLen}(n)$ and $f(n) = \mathrm{bitLen}(\mathrm{bitLen}(n))$).
3. **Universal Collatz Log-to-Natural Density Tauberian Theorem** — for any predicate $P : \mathbb{N} \to \mathrm{Prop}$ that is doubling-invariant ($P(2n) \iff P(n)$ for $n \ge 1$) and forward-invariant under the Syracuse map ($P(n) \implies P(S(n))$ for odd $n \ge 1$), logarithmic density $0$ implies asymptotic natural density $0$. In particular, the set of positive integers whose Collatz orbit never reaches $1$ has logarithmic density $0$ if and only if it has asymptotic natural density $0$.

A companion mathematical and formalization paper is included in [`paper/main.tex`](paper/main.tex) ([`paper/main.pdf`](paper/main.pdf)).

> **Scope & Limitations:** This formalization does **not** prove the full Collatz Conjecture. Density-1 results cannot eliminate zero-density counterexamples such as divergent orbits or nontrivial cycles.

---

## Related Work & Context

In his landmark paper *"Almost all orbits of the Collatz map attain almost bounded values"* ([arXiv:1909.03562](https://arxiv.org/abs/1909.03562); *Forum of Mathematics, Pi*, 2022), Terence Tao proved almost-boundedness in **logarithmic density** and posed the upgrade to **natural density** in Remark 1.16.

In 2026, two independent preprints also addressed Tao's Remark 1.16:
- **Humam Al-Jammas, Alexander Kolpakov, and Yi Den Luo**, *"Ternary Residue Mixing and Natural Density Descent for the Collatz Map"* (August 2026, HAL `hal-05716421`), establishing natural-density descent with super-polynomial decay via paired 2-adic valuation averaging, ternary Fourier bounds, and $\ell^1$ residue mixing, accompanied by Lean scripts checking selected components.
- **Jaan Allikvere** (2026), carrying out Remark 1.16 via sum-conditioned super-polynomial Fourier decay, fine-scale affine mixing, and effective irrationality measures (linear forms in logarithms).

**What this repository contributes:**
- **Complete end-to-end, zero-Mathlib machine verification:** Every step — from Peano `Nat` and Bishop regular Cauchy reals (`EReal`) through 3-adic Fourier decay, 3-adic total-variation mixing, and natural-density descent — is formally verified in core Lean 4 with zero external packages, compiling from scratch in ~4.5 minutes and passing full C++ kernel replay (`Lean.Kernel.Environment.replay`).
- **Elementary, Baker-free proof architecture:** Uses zero linear forms in logarithms, zero renewal theory, and zero Stirling's formula — combining pair-decoupled martingale Fourier decay, height-truncated 2-adic injectivity pigeonhole, fixed-shift 3-adic TV mixing, pure-`Nat` binary-string renewal, and a scale-coupled fixed-shift natural-density functional.
- **Explicit quantitative & structural theorems verified end-to-end:** Uniform quasi-polynomial $C \exp(-c (\ln \mathrm{bitLen}\,B)^2)$ natural-density decay, all-$A$ super-polynomial $O_A((\mathrm{bitLen}\,B)^{-A})$ decay, and the universal Collatz log-to-natural density Tauberian transfer theorem.

---

## Quick Independent Verification (2 Commands)

This repository has **zero external dependencies** (`lake-manifest.json` has `"packages": []`) and uses an official pinned Lean 4 release (`leanprover/lean4:v4.36.0`).

```bash
# 1. Clean-room build from source (39 Lean library files, 75,046 lines, zero warnings)
lake build

# 2. Independent C++ kernel replay of ALL 13,882 constants + axiom audit
lake env lean --run Verify.lean
```

**What `Verify.lean` checks:**
- Confirms `0` non-`Init`/`Std` external modules.
- Confirms `0` custom `axiom` declarations, `0` project `opaque` declarations, and `0` project `unsafe` declarations across all 38 project modules (`13,882` constants).
- Re-typechecks **every constant** in the entire repository from scratch inside a clean Lean-core-only `Kernel.Environment` using `Lean.Kernel.Environment.replay` (the underlying C++ kernel replay API used by `lean4checker`).
- Confirms inside the freshly replayed `Kernel.Environment` that all 8 flagship theorems in `IndependentAudit` — and all `13,818` kernel project constants repository-wide — depend strictly on Lean's three standard foundational axioms:
  `[Classical.choice, Quot.sound, propext]`
  (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

---

## Human-Auditable Trust Base (`CollatzMoonshot/StatementCheck.lean`)

To confirm that the theorem statements have not been weakened, rendered vacuous, or tied to buggy internal definitions, a referee only needs to read the first ~180 lines of [`CollatzMoonshot/StatementCheck.lean`](CollatzMoonshot/StatementCheck.lean).

All pure-`Nat` statements in `namespace IndependentAudit` are formulated **without referencing a single internal repository definition** in their types, using only these core Lean definitions:

```lean
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter f k (f n)

def oddPart (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 0 then oddPart (n / 2) else n

def syracuse (n : Nat) : Nat :=
  oddPart (3 * n + 1)

noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | X + 1 => count P X + if P (X + 1) then 1 else 0

def HasNatDensityZero (P : Nat → Prop) : Prop :=
  ∀ M : Nat, M ≥ 1 → ∃ X0 : Nat, ∀ X : Nat, X ≥ X0 → M * count P X ≤ X

def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else bitLen (n / 2) + 1
```

(Logarithmic density zero `HasLogDensityZero` is similarly defined from scratch via dyadic shells $\frac{1}{J} \sum_{j=0}^{J-1} \frac{|\{n \in [2^j, 2^{j+1}) : P(n)\}|}{2^j} \to 0$, equivalent up to a universal constant factor to $\frac{1}{\ln N} \sum_{n \le N, P(n)} \frac{1}{n} \to 0$.)

### Headline Verified Theorems (`IndependentAudit.*`)

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `tao_natural_density` | $\forall f \to \infty,\; \mathrm{HasNatDensityZero}(\{n : \forall s,\; \mathrm{collatz}^s(n) \ge f(n)\})$ | `[propext, Classical.choice, Quot.sound]` |
| `superpoly_natural_density` | $\forall A,\; \exists C \ge 1,\; \forall B \ge 2,\; \forall X,\; (\mathrm{bitLen}\,B)^A \cdot \mathrm{count}(\mathrm{Bad}_B, X) \le C \cdot X$ | `[propext, Classical.choice, Quot.sound]` |
| `bitLen_natural_density_superpoly` | $\forall A,\; \exists C \ge 1,\; \forall X \ge 2,\; (\mathrm{bitLen}(\mathrm{bitLen}\,X))^A \cdot \mathrm{count}(\mathrm{Bad}_{\mathrm{bitLen}}, X) \le C \cdot X$ | `[propext, Classical.choice, Quot.sound]` |
| `iterated_bitLen_natural_density_superpoly` | $\forall A,\; \exists C \ge 1,\; \forall X \ge 2,\; (\mathrm{bitLen}^3 X)^A \cdot \mathrm{count}(\mathrm{Bad}_{\mathrm{bitLen}^2}, X) \le C \cdot X$ | `[propext, Classical.choice, Quot.sound]` |
| `tao_log_density` | $\forall f \to \infty,\; \mathrm{HasLogDensityZero}(\{n : \forall s,\; \mathrm{collatz}^s(n) \ge f(n)\})$ | `[propext, Classical.choice, Quot.sound]` |
| `log_density_zero_implies_nat_density_zero` | Doubling + forward Syracuse invariance $\implies (\mathrm{HasLogDensityZero}\,P \to \mathrm{HasNatDensityZero}\,P)$ | `[propext, Classical.choice, Quot.sound]` |
| `reachesOne_log_density_iff_nat_density` | $\mathrm{HasLogDensityZero}(\neg \mathrm{ReachesOne}) \iff \mathrm{HasNatDensityZero}(\neg \mathrm{ReachesOne})$ | `[propext, Classical.choice, Quot.sound]` |
| `quasipoly_natural_density` | $\exists C, c > 0,\; \forall B \ge 4,\; \forall X \ge 1,\; \mathrm{count}(\mathrm{Bad}_B, X) / X \le C \exp(-c (\ln \mathrm{bitLen}\,B)^2)$ *(over constructive `EReal`)* | `[propext, Classical.choice, Quot.sound]` |

---

## Proof Architecture

1. **Core Collatz Mechanics & Constructive Analysis (`ElemReal` / `ElemLog` / `ElemTrig`)**
   - `Basic.lean`, `Syracuse.lean`, `ParityTransducer.lean`, `DensityZero.lean`, `KrasikovLagarias.lean`: standard Collatz, accelerated map $T$, Syracuse map $S$, parity vectors, counting functions, and density definitions.
   - `ElemReal.lean`, `ElemLog.lean`, `ElemTrig.lean`: Bishop regular Cauchy reals (`EReal`), natural logarithm (`eln`), exponential (`eexp`), trigonometric functions, and complex exponentials (`EComplex`).

2. **3-Adic Syracuse Fourier Decay (Quasi-Polynomial & Super-Polynomial)**
   - `SyracuseMixing.lean`, `TiltedSyracuseEnergy.lean`, `GreenFunctionSyracuseEnergy.lean`, `SyracuseEntropyCore.lean`, `SyracuseEntropyVanishing.lean`: Syracuse measure pushforwards, energy/entropy identities, and basic 3-adic structure.
   - `FixedShiftSyracuseShell.lean`, `BlockInjectivityTaoBridge.lean`, `FrostmanFourierDecay.lean`, `ArchimedeanSyracuseDiscrepancy.lean`, `DeterministicSyracuseEquidistribution.lean`, `JointSyracuseEquidistribution.lean`, `SyracuseFourierDecay.lean`, `SyracuseCyclicIIR.lean`: fixed-shift Syracuse shells, deterministic equidistribution, and cyclic IIR recurrences.
   - `SuperpolyFourierCore.lean`, `SuperpolySyracuseFourier.lean`, `SuperpolyTiltedCore.lean`, `SuperpolyTiltedAndFixedShift.lean`, `AdelicSyracuseMixingAndL32Bridge.lean`: pair-decoupled martingale filtration + pure-algebraic LTE 2-adic uniformization (`pow9_order_pow2_lte`), yielding unconditional $O(\exp(-c(\ln m)^2))$ Fourier decay for both full and fixed-shift Syracuse measures on $\mathbb{Z}/3^m\mathbb{Z}$.

3. **Height-Truncated 2-Adic Injectivity Pigeonhole $\implies$ Log Density 1 (Tao 2019)**
   - `LiftedTiltedSyracuseAndCLTTaoBridge.lean`, `LogDensityTransport.lean`, `BeyondKorecNaturalDensity.lean`, `OrbitEnvelopeAndExcursionLLN.lean`, `PureTvTaoBridge.lean`, `UnconditionalAlmostBoundedOrbits.lean`:
     Combines 2-adic injectivity (`syrRational_injective`), a height-truncated fiber pigeonhole bound ($\le L \cdot 2^r / 3^{m+k} + 1$), finite-band Markov height tails ($\le m / (3L)$), and unnormalized Parseval to prove unconditional quasi-polynomial 3-adic total-variation mixing $\mathrm{syrTV}(m, 2m) \le C \exp(-c(\ln m)^2)$ and close Tao's logarithmic-density theorem.

4. **Fixed-Shift 3-Adic TV Mixing + Binary-String Renewal $\implies$ Natural Density 1 & Tauberian Transfer**
   - `FixedShiftTotalVariation.lean`: upgrades height-truncated pigeonhole to uniform, all-scale, finite-truncation **fixed-shift** total-variation mixing `syrFixedTVTrunc`.
   - `SubpolyDensityAndPhaseTransition.lean`, `ArbitraryCycleAndSpectralDichotomy.lean`, `UnconditionalNaturalDensityOrbits.lean`: proves the pure-`Nat` binary-string renewal bound (`negBin_log_curve_sum_le ≤ 51`) and short-scale deterministic Syracuse pushforward inequality (`odd_nat_density_le_log_density_of_S_inv`), yielding both `logDensityZero_implies_natDensityZero_of_collatz_inv` and `std_collatz_almost_bounded_natural_density_unconditional`.

5. **Scale-Coupled Fixed-Shift Functional $\implies$ Quasi-Polynomial & Super-Polynomial Natural-Density Decay**
   - `SuperpolyNaturalDensityOrbits.lean`: bypasses logarithmic density directly via the scale-coupled fixed-shift natural-density functional
     $$\mathrm{syrNatDens}(P, M, Z) = \frac{1}{Z} \sum_{r < R(M,Z)} \sum_{w < 3^M} \mathrm{fixedShiftCount}(M, r, w) \cdot \mathrm{oddResCount}\!\left(P, M, \left\lfloor \frac{3^M Z}{2^r} \right\rfloor, w\right),$$
     combining exact lifted pushforward, exact convex marginal contraction via fixed-shift TV mixing, and a $2^{2^j}$ dyadic-level geometric descent to prove uniform $O(\exp(-c(\ln \mathrm{bitLen}\,B)^2))$ and all-$A$ super-polynomial $O_A((\mathrm{bitLen}\,B)^{-A})$ natural-density bounds.

---

## Verification Summary & Provenance

- **Toolchain:** `leanprover/lean4:v4.36.0` (official `elan` release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **External dependencies:** None (`lake-manifest.json` has `"packages": []`)
- **Source footprint:** 39 `.lean` library files (`38` in `CollatzMoonshot/` + `CollatzMoonshot.lean`), `75,046` lines total
- **Static hygiene audit (outside comments across all 39 library files):**
  - `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `@[extern]`, `0` `@[csimp]`, `0` `partial def`, `0` `opaque`, `0` `set_option`, `0` `import Lean`, `0` `elab`/`macro`/`syntax`/`initialize`
- **Cold clean-room build & kernel replay timings** (Windows workstation, zero cached `.lake` artifacts):
  - `lake build` (80 jobs, zero errors, zero warnings): **268.5 s (~4.5 min)**
  - `lake env lean --run Verify.lean` (full-repository C++ `Lean.Kernel.Environment.replay` of all `13,882` constants / `13,818` kernel constants + full axiom audit): **218.5 s (~3.6 min; 200.0 s in kernel replay)** — `=== ALL CHECKS PASSED ===` (exit code `0`)
- **CI:** [`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs cold `lake build` and `lake env lean --run Verify.lean` from scratch on Ubuntu.
- **Provenance / AI-Assisted Formalization:** This Lean 4 formalization was developed with substantial LLM / agentic AI assistance. Because every proof term is checked mechanically by the unmodified Lean 4.36.0 C++ kernel (`Lean.Kernel.Environment.replay`) against the minimal core-`Nat` trust base in [`StatementCheck.lean`](CollatzMoonshot/StatementCheck.lean), correctness depends solely on Lean's kernel and the human-auditable theorem statements rather than on trust in the authoring process.

---

## References & License

- Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum of Mathematics, Pi **10** (2022), e12, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562).
- Humam Al-Jammas, Alexander Kolpakov, and Yi Den Luo, *Ternary Residue Mixing and Natural Density Descent for the Collatz Map*, HAL preprint `hal-05716421` (August 2026).
- Jaan Allikvere, preprint on natural-density Collatz descent and sum-conditioned Fourier decay addressing Tao's Remark 1.16 (2026).

Released under the [Apache 2.0 License](LICENSE).
