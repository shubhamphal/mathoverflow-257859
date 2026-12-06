# mathoverflow-257859

Lean 4 formalization resolving [MathOverflow question 257859](https://mathoverflow.net/questions/257859) (posed by Mare, December 22, 2016) by proving the existence of finite-dimensional non-semisimple local two-sided self-injective associative algebras over a field with vanishing first Hochschild cohomology and determining an exact period-6 cohomology law across an infinite Frobenius family.

## Main results

- **Degree-one Hochschild cohomology and Frobenius self-injectivity** (`hochschildExtOneAddEquiv`, `subsingleton_hochschildExtOne_iff`, `nontrivial_hochschildExtOne_iff`, `selfInjective_of_frobeniusForm`): establishes `Ext^1_{A (x)_K A^op}(A, A) ~= Der_K(A, A) / InnDer_K(A)` for any unital associative algebra `A` over a field `K` directly from the augmentation short exact sequence, and proves both left and right self-injectivity from any `K`-linear form with trivial left kernel when `dim_K A < infinity`.
- **Frobenius-twisted family `A_d`, exact period-6 law, and minimal counterexample `A_5`** (`FrobAlg.defining_relations`, `FrobAlg.finrank_frobAlg`, `FrobAlg.instIsLocalRing`, `FrobAlg.not_isSemisimpleRing_frobAlg`, `FrobAlg.jacobsonRadical_nilpotency_frobAlg`, `FrobAlg.frobeniusForm_nondegenerate`, `FrobAlg.frobeniusForm_nakayama_of_odd`, `FrobAlg.selfInjective_frobAlg`, `FrobAlg.finrank_center_frobAlg`, `FrobAlg.finrank_outerDerivations_frobAlg`, `natCard_hochschildExtOne_frobAlg`, `subsingleton_hochschildExtOne_frobAlg_iff`, `minimal_counterexample_frobAlg5`, `infinite_family_vanishing_hochschildExtOne`, `not_main`): constructs for each `d >= 1` a local non-semisimple two-sided Frobenius `F_2`-algebra `A_d` of dimension `2d(d + 3)` and radical nilpotency index `d + 4` with residue field `F_{2^d}` and odd-`d` Nakayama automorphism `x^i y^j u |-> x^i y^j u^8`, computes `dim_{F_2} Z(A_d)` and `dim_{F_2} HH^1(A_d)` for all `d >= 1` (`3 * 1_{2|d} + 2 * 1_{3|d}` for `d >= 3`, so `HH^1(A_d) = 0` iff `d > 1` and `gcd(d, 6) = 1`), and obtains the minimal 80-dimensional example `A_5` and the infinite family `A_{6n+5}`.
- **Unconditional commutative and one-generator nonvanishing** (`nontrivial_hochschildExtOne_of_commRing`, `nontrivial_hochschildExtOne_truncSkewPoly`): proves over every field `K` (including imperfect fields) that `Ext^1_{A^e}(A, A) != 0` for all finite-dimensional commutative local non-semisimple `K`-algebras `A` (without self-injectivity) and for all one-generator truncated skew-polynomial local Frobenius `K`-algebras `L[x; sigma] / (x^n)` with `[L : K] < infinity`, `sigma in Aut_K(L)`, and `n >= 2`.

## Repository layout

- `Mathoverflow257859.lean` -- self-contained definitions and complete proofs of all 19 exported theorems.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/mathoverflow_257859.tex` and `paper/mathoverflow_257859.pdf` -- companion exposition with line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
