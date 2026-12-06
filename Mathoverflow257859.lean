module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Module.Injective
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Vanishing First Hochschild Cohomology of Local Self-Injective Algebras

This module resolves MathOverflow question 257859 (posed by Mare, December 2016), asking whether a
non-semisimple local self-injective finite-dimensional algebra `A` over a field `K` can have
vanishing first Hochschild cohomology `Ext¹_{A ⊗_K Aᵐᵒᵖ}(A, A) = 0`, by answering affirmatively
(and thereby refuting universal nonvanishing of first Hochschild cohomology), together with a
complete period-`6` dimension classification across an infinite family of non-homogeneous
Frobenius-twisted local Frobenius `𝔽₂`-algebras and sharp unconditional nonvanishing theorems in
the commutative and one-generator skew-polynomial regimes.

## Main results

* `Mathoverflow257859.hochschildExtOneAddEquiv`: for any field `K` and unital associative
  `K`-algebra `A`, the augmentation short exact sequence identifies
  `Ext¹_{A ⊗_K Aᵐᵒᵖ}(A, A)` additively with `OuterDerivations K A` (`Der_K(A, A) / InnDer_K(A)`).
* `Mathoverflow257859.FrobAlg`: for every `d ≥ 1`, the `2 d (d + 3)`-dimensional unital associative
  `𝔽₂`-algebra `A_d = 𝔽_{2^d}⟨x, y⟩ / (u x - x u², u y - y u², y x - x y - y², x² - y^{d+2},
  y^{d+3})`, proved local, non-semisimple of radical nilpotency index `d + 4` with residue field
  `𝔽_{2^d}`, and two-sided Frobenius (hence both left and right self-injective) with explicit
  Nakayama automorphism `ν_d(x^i y^j u) = x^i y^j u⁸`.
* `Mathoverflow257859.FrobAlg.finrank_center_frobAlg` and
  `Mathoverflow257859.FrobAlg.finrank_outerDerivations_frobAlg`: exact center and first Hochschild
  cohomology dimensions for all `d ≥ 1`, giving for all `d ≥ 3` the period-`6` formula
  `dim_{𝔽₂} HH¹(A_d) = (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 2 else 0)`, and the exact
  vanishing criterion `subsingleton_hochschildExtOne_frobAlg_iff`:
  `Subsingleton (Ext¹_{A_d^e}(A_d, A_d)) ↔ 1 < d ∧ Nat.Coprime d 6` (with `A_5` of dimension `80`
  uniquely minimal in the family, and infinitely many pairwise non-isomorphic counterexamples).
* `Mathoverflow257859.nontrivial_hochschildExtOne_of_commRing`: unconditional nonvanishing
  `Ext¹_{A^e}(A, A) ≠ 0` for every finite-dimensional commutative local non-semisimple algebra `A`
  over an arbitrary (possibly imperfect) field `K`, establishing Mare's remark in full generality.
* `Mathoverflow257859.nontrivial_hochschildExtOne_truncSkewPoly`: every truncated skew-polynomial
  algebra `L[x; σ] / (x^n)` (`[L : K] < ∞`, `σ ∈ Aut_K(L)`, `n ≥ 2`) is a local non-semisimple
  two-sided Frobenius `K`-algebra with `Ext¹ ≠ 0`, showing two radical generators are necessary.
* `Mathoverflow257859.not_main`: explicit refutation of universal nonvanishing of first
  Hochschild cohomology for local self-injective algebras via `K = ZMod 2` and `A = FrobAlg 5`.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory Polynomial

namespace Mathoverflow257859

/-! ### Section 1: Derivations, Outer Derivations, and First Hochschild Cohomology -/

section HochschildExt1

variable (K A : Type) [Field K] [Ring A] [Algebra K A]

lemma algebraDerivations_add {f g : A →ₗ[K] A}
    (hf : ∀ a b : A, f (a * b) = f a * b + a * f b)
    (hg : ∀ a b : A, g (a * b) = g a * b + a * g b) (a b : A) :
    (f + g) (a * b) = (f + g) a * b + a * (f + g) b := by
  simp only [LinearMap.add_apply, hf a b, hg a b, add_mul, mul_add]
  abel

lemma algebraDerivations_zero (a b : A) :
    (0 : A →ₗ[K] A) (a * b) = (0 : A →ₗ[K] A) a * b + a * (0 : A →ₗ[K] A) b := by
  simp

lemma algebraDerivations_smul (c : K) {f : A →ₗ[K] A}
    (hf : ∀ a b : A, f (a * b) = f a * b + a * f b) (a b : A) :
    (c • f) (a * b) = (c • f) a * b + a * (c • f) b := by
  simp [LinearMap.smul_apply, hf a b, smul_add]

/-- The `K`-vector space of `K`-linear derivations `D : A → A` of a (not necessarily commutative)
`K`-algebra `A`. -/
def algebraDerivations : Submodule K (A →ₗ[K] A) where
  carrier := {f | ∀ a b : A, f (a * b) = f a * b + a * f b}
  add_mem' := algebraDerivations_add K A
  zero_mem' := algebraDerivations_zero K A
  smul_mem' := algebraDerivations_smul K A

lemma mem_algebraDerivations {f : A →ₗ[K] A} :
    f ∈ algebraDerivations K A ↔ ∀ a b : A, f (a * b) = f a * b + a * f b :=
  Iff.rfl

lemma derivation_map_one {f : A →ₗ[K] A} (hf : f ∈ algebraDerivations K A) : f 1 = 0 := by
  have h := hf 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

lemma derivation_map_algebraMap {f : A →ₗ[K] A} (hf : f ∈ algebraDerivations K A) (c : K) :
    f (algebraMap K A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, derivation_map_one K A hf, smul_zero]

lemma innerDerLinear_add (w : A) (a b : A) :
    (a + b) * w - w * (a + b) = (a * w - w * a) + (b * w - w * b) := by
  simp only [add_mul, mul_add]
  abel

lemma innerDerLinear_smul (w : A) (c : K) (a : A) :
    (c • a) * w - w * (c • a) = c • (a * w - w * a) := by
  simp [smul_sub]

lemma innerDerLinear_leibniz (w a b : A) :
    (a * b) * w - w * (a * b) = (a * w - w * a) * b + a * (b * w - w * b) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

lemma innerDerMap_add (w₁ w₂ : A) :
    (⟨{ toFun := fun a => a * (w₁ + w₂) - (w₁ + w₂) * a
        map_add' := innerDerLinear_add A (w₁ + w₂)
        map_smul' := innerDerLinear_smul K A (w₁ + w₂) },
      innerDerLinear_leibniz A (w₁ + w₂)⟩ : algebraDerivations K A) =
    ⟨{ toFun := fun a => a * w₁ - w₁ * a
       map_add' := innerDerLinear_add A w₁
       map_smul' := innerDerLinear_smul K A w₁ },
      innerDerLinear_leibniz A w₁⟩ +
    ⟨{ toFun := fun a => a * w₂ - w₂ * a
       map_add' := innerDerLinear_add A w₂
       map_smul' := innerDerLinear_smul K A w₂ },
      innerDerLinear_leibniz A w₂⟩ := by
  ext a
  simp only [Submodule.coe_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
    mul_add, add_mul]; abel

lemma innerDerMap_smul (c : K) (w : A) :
    (⟨{ toFun := fun a => a * (c • w) - (c • w) * a
        map_add' := innerDerLinear_add A (c • w)
        map_smul' := innerDerLinear_smul K A (c • w) },
      innerDerLinear_leibniz A (c • w)⟩ : algebraDerivations K A) =
    c • ⟨{ toFun := fun a => a * w - w * a
           map_add' := innerDerLinear_add A w
           map_smul' := innerDerLinear_smul K A w },
          innerDerLinear_leibniz A w⟩ := by
  ext a; simp [smul_sub]

/-- The `K`-linear inner-derivation map `w ↦ (a ↦ a * w - w * a)` into `algebraDerivations K A`. -/
def innerDerivationMap : A →ₗ[K] algebraDerivations K A where
  toFun w :=
    ⟨{ toFun := fun a => a * w - w * a
       map_add' := innerDerLinear_add A w
       map_smul' := innerDerLinear_smul K A w },
      innerDerLinear_leibniz A w⟩
  map_add' := innerDerMap_add K A
  map_smul' := innerDerMap_smul K A

instance instAddCommGroupDer : AddCommGroup (algebraDerivations K A) :=
  Submodule.addCommGroup (algebraDerivations K A)
/-- The `K`-subspace of inner derivations inside `algebraDerivations K A`. -/
def innerDerivations : Submodule K (algebraDerivations K A) :=
  LinearMap.range (innerDerivationMap K A)

/-- The `K`-vector space `Der_K(A, A) / InnDer_K(A)` of outer derivations of `A`. -/
abbrev OuterDerivations : Type :=
  algebraDerivations K A ⧸ innerDerivations K A

lemma ker_innerDerivationMap :
    LinearMap.ker (innerDerivationMap K A) = (Subalgebra.center K A).toSubmodule := by
  ext w
  simp only [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.ext_iff, innerDerivationMap,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, LinearMap.zero_apply, sub_eq_zero,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]

lemma finrank_innerDerivations_add_center [FiniteDimensional K A] :
    Module.finrank K (innerDerivations K A) + Module.finrank K (Subalgebra.center K A) =
      Module.finrank K A := by
  have h := LinearMap.finrank_range_add_finrank_ker (innerDerivationMap K A)
  rw [ker_innerDerivationMap] at h
  exact h

private lemma enveloping_smul_def (a b x : A) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    (a ⊗ₜ[K] MulOpposite.op b) • x = a * x * b := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  have h := AlgHom.mulLeftRight_apply K A a (MulOpposite.op b) x
  simpa [AlgHom.mulLeftRight] using h

private noncomputable def envelopingAug :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    (A ⊗[K] Aᵐᵒᵖ) →ₗ[A ⊗[K] Aᵐᵒᵖ] A :=
  letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  { toFun := fun z => z • (1 : A)
    map_add' := fun x y => add_smul x y (1 : A)
    map_smul' := fun r x => mul_smul r x (1 : A) }

private lemma envelopingAug_tmul (a b : A) :
    envelopingAug K A (a ⊗ₜ[K] MulOpposite.op b) = a * b := by
  change (letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    (a ⊗ₜ[K] MulOpposite.op b) • (1 : A)) = a * b
  rw [enveloping_smul_def, mul_one]

private lemma envelopingAug_surjective : Function.Surjective (envelopingAug K A) := by
  intro a
  refine ⟨a ⊗ₜ[K] MulOpposite.op 1, ?_⟩
  rw [envelopingAug_tmul, mul_one]

private lemma augDiff_mem_ker (a : A) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - 1 ⊗ₜ[K] MulOpposite.op a ∈ LinearMap.ker (envelopingAug K A) := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  rw [LinearMap.mem_ker, map_sub]
  change envelopingAug K A (a ⊗ₜ[K] MulOpposite.op 1) -
    envelopingAug K A (1 ⊗ₜ[K] MulOpposite.op a) = 0
  rw [envelopingAug_tmul, envelopingAug_tmul, mul_one, one_mul, sub_self]

private lemma augHom_to_der {K A : Type} [Field K] [Ring A] [Algebra K A] :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    ∀ f : LinearMap.ker (envelopingAug K A) →ₗ[A ⊗[K] Aᵐᵒᵖ] A,
      ∃ D : algebraDerivations K A,
        ∀ a : A, (D : A →ₗ[K] A) a =
          f ⟨a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - 1 ⊗ₜ[K] MulOpposite.op a, augDiff_mem_ker K A a⟩ := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  intro f
  let g : A → A := fun a =>
    f ⟨a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - 1 ⊗ₜ[K] MulOpposite.op a, augDiff_mem_ker K A a⟩
  have hadd : ∀ a b : A, g (a + b) = g a + g b := by
    intro a b
    dsimp only [g]
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_add, TensorProduct.add_tmul, MulOpposite.op_add,
      TensorProduct.tmul_add]
    abel
  have hsmul : ∀ (c : K) (a : A), g (c • a) = c • g a := by
    intro c a
    have hkey : (⟨(c • a) ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op (c • a),
        augDiff_mem_ker K A (c • a)⟩ : LinearMap.ker (envelopingAug K A)) =
      (algebraMap K A c ⊗ₜ[K] MulOpposite.op (1 : A)) •
        ⟨a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op a, augDiff_mem_ker K A a⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower]
      change (c • a) ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op (c • a) =
        (algebraMap K A c ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * (a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op a)
      rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mul_one, ← Algebra.smul_def, MulOpposite.op_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
    dsimp only [g]
    rw [hkey, map_smul, enveloping_smul_def, mul_one, Algebra.smul_def]
  have hleib : ∀ a b : A, g (a * b) = g a * b + a * g b := by
    intro a b
    have hkey : (⟨(a * b) ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op (a * b),
        augDiff_mem_ker K A (a * b)⟩ : LinearMap.ker (envelopingAug K A)) =
      ((1 : A) ⊗ₜ[K] MulOpposite.op b) •
        ⟨a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op a, augDiff_mem_ker K A a⟩ +
      (a ⊗ₜ[K] MulOpposite.op (1 : A)) •
        ⟨b ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op b, augDiff_mem_ker K A b⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
      change (a * b) ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op (a * b) =
        ((1 : A) ⊗ₜ[K] MulOpposite.op b) * (a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op a) +
        (a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * (b ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op b)
      simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        MulOpposite.op_mul]
      abel
    dsimp only [g]
    rw [hkey, map_add, map_smul, map_smul, enveloping_smul_def, enveloping_smul_def,
      one_mul, mul_one]
  exact ⟨⟨⟨⟨g, hadd⟩, hsmul⟩, hleib⟩, fun _ => rfl⟩

private noncomputable def augKerToDer :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    (LinearMap.ker (envelopingAug K A) →ₗ[A ⊗[K] Aᵐᵒᵖ] A) →+ algebraDerivations K A :=
  letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  { toFun := fun f => (augHom_to_der f).choose
    map_zero' := by
      ext a
      change ((augHom_to_der (0 : LinearMap.ker (envelopingAug K A) →ₗ[A ⊗[K] Aᵐᵒᵖ] A)).choose :
        A →ₗ[K] A) a = 0
      rw [(augHom_to_der (0 : LinearMap.ker (envelopingAug K A) →ₗ[A ⊗[K] Aᵐᵒᵖ] A)).choose_spec a]
      rfl
    map_add' := fun f₁ f₂ => by
      ext a
      change ((augHom_to_der (f₁ + f₂)).choose : A →ₗ[K] A) a =
        ((augHom_to_der f₁).choose : A →ₗ[K] A) a + ((augHom_to_der f₂).choose : A →ₗ[K] A) a
      rw [(augHom_to_der (f₁ + f₂)).choose_spec a, (augHom_to_der f₁).choose_spec a,
        (augHom_to_der f₂).choose_spec a]
      rfl }

private noncomputable def derLiftMap (D : A →ₗ[K] A) : (A ⊗[K] Aᵐᵒᵖ) →ₗ[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K (fun (a : A) (b : Aᵐᵒᵖ) => -(a * D b.unop))
    (fun a₁ a₂ b => by simp only [add_mul, neg_add_rev]; abel)
    (fun c a b => by simp only [smul_mul_assoc, smul_neg])
    (fun a b₁ b₂ => by simp only [MulOpposite.unop_add, map_add, mul_add, neg_add_rev]; abel)
    (fun c a b => by simp only [MulOpposite.unop_smul, map_smul, mul_smul_comm, smul_neg])

private noncomputable def derAuxLiftMap (D : A →ₗ[K] A) (w : A) : (A ⊗[K] Aᵐᵒᵖ) →ₗ[K] A :=
  TensorProduct.lift <| LinearMap.mk₂ K (fun (u : A) (v : Aᵐᵒᵖ) => u * w * D v.unop)
    (fun u₁ u₂ v => by simp only [add_mul])
    (fun c u v => by simp only [smul_mul_assoc])
    (fun u v₁ v₂ => by simp only [MulOpposite.unop_add, map_add, mul_add])
    (fun c u v => by simp only [MulOpposite.unop_smul, map_smul, mul_smul_comm])

private lemma der_to_augHom (D : algebraDerivations K A) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    ∃ f : LinearMap.ker (envelopingAug K A) →ₗ[A ⊗[K] Aᵐᵒᵖ] A,
      ∀ z : LinearMap.ker (envelopingAug K A), f z = derLiftMap K A (D : A →ₗ[K] A) z.1 := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  let ψ : (A ⊗[K] Aᵐᵒᵖ) →ₗ[K] A := derLiftMap K A (D : A →ₗ[K] A)
  have hsmul : ∀ (r : A ⊗[K] Aᵐᵒᵖ) (z : A ⊗[K] Aᵐᵒᵖ),
      ψ (r * z) = r • ψ z - derAuxLiftMap K A (D : A →ₗ[K] A) (envelopingAug K A z) r := by
    intro r z
    induction r using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, map_zero, sub_zero, this.zero_smul]
    | add r₁ r₂ hr₁ hr₂ =>
      rw [add_mul, map_add, hr₁, hr₂, add_smul, map_add]
      abel
    | tmul u v =>
      induction z using TensorProduct.induction_on with
      | zero =>
        simp only [mul_zero, map_zero, smul_zero, derAuxLiftMap, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, zero_mul, sub_zero]
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [mul_add, map_add, hz₁, hz₂, smul_add, derAuxLiftMap, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, mul_add, add_mul]
        abel
      | tmul a b =>
        rcases v with ⟨v⟩
        rcases b with ⟨b⟩
        change derLiftMap K A (D : A →ₗ[K] A)
            ((u ⊗ₜ[K] MulOpposite.op v) * (a ⊗ₜ[K] MulOpposite.op b)) =
          (u ⊗ₜ[K] MulOpposite.op v) •
            derLiftMap K A (D : A →ₗ[K] A) (a ⊗ₜ[K] MulOpposite.op b) -
          derAuxLiftMap K A (D : A →ₗ[K] A)
            (envelopingAug K A (a ⊗ₜ[K] MulOpposite.op b)) (u ⊗ₜ[K] MulOpposite.op v)
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, envelopingAug_tmul]
        simp only [derLiftMap, derAuxLiftMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          MulOpposite.unop_op, enveloping_smul_def, D.2 b v, mul_add, mul_neg, neg_mul, mul_assoc]
        abel
  refine ⟨{ toFun := fun z => ψ z.1
            map_add' := fun z₁ z₂ => map_add ψ z₁.1 z₂.1
            map_smul' := fun r z => by
              change ψ (r * z.1) = r • ψ z.1
              have hz : envelopingAug K A z.1 = 0 := z.2
              rw [hsmul r z.1, hz]
              have h0 : ∀ t : A ⊗[K] Aᵐᵒᵖ, derAuxLiftMap K A (D : A →ₗ[K] A) 0 t = 0 := by
                intro t
                induction t using TensorProduct.induction_on with
                | zero => simp
                | tmul u v => simp [derAuxLiftMap]
                | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
              rw [h0 r, sub_zero] }, fun _ => rfl⟩

private lemma augKerToDer_bijective : Function.Bijective (augKerToDer K A) := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  constructor
  · intro f₁ f₂ hf
    have hdiff : ∀ b : A,
        (f₁ - f₂) ⟨b ⊗ₜ[K] (1 : Aᵐᵒᵖ) - 1 ⊗ₜ[K] MulOpposite.op b, augDiff_mem_ker K A b⟩ = 0 := by
      intro b
      have h1 := (augHom_to_der f₁).choose_spec b
      have h2 := (augHom_to_der f₂).choose_spec b
      have h12 : ((augKerToDer K A f₁ : A →ₗ[K] A) b) = (augKerToDer K A f₂ : A →ₗ[K] A) b :=
        congrArg (fun D : algebraDerivations K A => (D : A →ₗ[K] A) b) hf
      change f₁ _ - f₂ _ = 0
      rw [← h1, ← h2]
      exact sub_eq_zero.mpr h12
    have hdecomp : ∀ w : A ⊗[K] Aᵐᵒᵖ,
        ∃ hmem : w - envelopingAug K A w ⊗ₜ[K] (1 : Aᵐᵒᵖ) ∈ LinearMap.ker (envelopingAug K A),
          (f₁ - f₂) ⟨w - envelopingAug K A w ⊗ₜ[K] (1 : Aᵐᵒᵖ), hmem⟩ = 0 := by
      intro w
      have hmem : w - envelopingAug K A w ⊗ₜ[K] (1 : Aᵐᵒᵖ) ∈
          LinearMap.ker (envelopingAug K A) := by
        rw [LinearMap.mem_ker, map_sub]
        change envelopingAug K A w - envelopingAug K A (_ ⊗ₜ[K] MulOpposite.op 1) = 0
        rw [envelopingAug_tmul, mul_one, sub_self]
      refine ⟨hmem, ?_⟩
      induction w using TensorProduct.induction_on with
      | zero =>
        convert map_zero (f₁ - f₂)
        simp
      | add w₁ w₂ hw₁ hw₂ =>
        have hm₁ : w₁ - envelopingAug K A w₁ ⊗ₜ[K] (1 : Aᵐᵒᵖ) ∈
            LinearMap.ker (envelopingAug K A) := by
          rw [LinearMap.mem_ker, map_sub]
          change envelopingAug K A w₁ - envelopingAug K A (_ ⊗ₜ[K] MulOpposite.op 1) = 0
          rw [envelopingAug_tmul, mul_one, sub_self]
        have hm₂ : w₂ - envelopingAug K A w₂ ⊗ₜ[K] (1 : Aᵐᵒᵖ) ∈
            LinearMap.ker (envelopingAug K A) := by
          rw [LinearMap.mem_ker, map_sub]
          change envelopingAug K A w₂ - envelopingAug K A (_ ⊗ₜ[K] MulOpposite.op 1) = 0
          rw [envelopingAug_tmul, mul_one, sub_self]
        have heq : (⟨w₁ + w₂ - envelopingAug K A (w₁ + w₂) ⊗ₜ[K] (1 : Aᵐᵒᵖ), hmem⟩ :
            LinearMap.ker (envelopingAug K A)) =
          ⟨w₁ - envelopingAug K A w₁ ⊗ₜ[K] (1 : Aᵐᵒᵖ), hm₁⟩ +
          ⟨w₂ - envelopingAug K A w₂ ⊗ₜ[K] (1 : Aᵐᵒᵖ), hm₂⟩ := by
          apply Subtype.ext
          simp only [Submodule.coe_add, map_add, TensorProduct.add_tmul]
          abel
        rw [heq, map_add, hw₁ hm₁, hw₂ hm₂, add_zero]
      | tmul a b =>
        induction b using MulOpposite.rec' with
        | h b =>
          have heq : (⟨a ⊗ₜ[K] MulOpposite.op b -
              envelopingAug K A (a ⊗ₜ[K] MulOpposite.op b) ⊗ₜ[K] (1 : Aᵐᵒᵖ), hmem⟩ :
              LinearMap.ker (envelopingAug K A)) =
            -((a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) •
              ⟨b ⊗ₜ[K] (1 : Aᵐᵒᵖ) - 1 ⊗ₜ[K] MulOpposite.op b, augDiff_mem_ker K A b⟩) := by
            apply Subtype.ext
            rw [Submodule.coe_neg, Submodule.coe_smul_of_tower]
            change a ⊗ₜ[K] MulOpposite.op b -
                envelopingAug K A (a ⊗ₜ[K] MulOpposite.op b) ⊗ₜ[K] (1 : Aᵐᵒᵖ) =
              -((a ⊗ₜ[K] (1 : Aᵐᵒᵖ)) * (b ⊗ₜ[K] (1 : Aᵐᵒᵖ) - 1 ⊗ₜ[K] MulOpposite.op b))
            simp only [envelopingAug_tmul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
              one_mul, neg_sub]
          let := (envelopingAug K A).ker.addCommGroup; rw [heq, map_neg, map_smul, hdiff b]; simp
    ext z
    obtain ⟨hmem, h0⟩ := hdecomp z.1
    have hz : (⟨z.1 - envelopingAug K A z.1 ⊗ₜ[K] (1 : Aᵐᵒᵖ), hmem⟩ :
        LinearMap.ker (envelopingAug K A)) = z := by
      apply Subtype.ext
      simp [show envelopingAug K A z.1 = 0 from z.2]
    rw [hz] at h0
    exact sub_eq_zero.mp h0
  · intro D
    obtain ⟨f, hf⟩ := der_to_augHom K A D
    refine ⟨f, ?_⟩
    ext a
    change ((augHom_to_der f).choose : A →ₗ[K] A) a = (D : A →ₗ[K] A) a
    rw [(augHom_to_der f).choose_spec a, hf]
    simp [derLiftMap, derivation_map_one K A D.2]

private lemma augKerToDer_mem_inner_iff :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    ∀ f : LinearMap.ker (envelopingAug K A) →ₗ[A ⊗[K] Aᵐᵒᵖ] A,
      augKerToDer K A f ∈ innerDerivations K A ↔
        ∃ g : (A ⊗[K] Aᵐᵒᵖ) →ₗ[A ⊗[K] Aᵐᵒᵖ] A,
          g.comp (LinearMap.ker (envelopingAug K A)).subtype = f := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  intro f
  constructor
  · rintro ⟨w, hw⟩
    let g : (A ⊗[K] Aᵐᵒᵖ) →ₗ[A ⊗[K] Aᵐᵒᵖ] A :=
      { toFun := fun z => z • w
        map_add' := fun x y => add_smul x y w
        map_smul' := fun r x => mul_smul r x w }
    refine ⟨g, (augKerToDer_bijective K A).1 ?_⟩
    ext a
    rw [← hw]
    change ((augHom_to_der (g.comp _)).choose : A →ₗ[K] A) a = a * w - w * a
    rw [(augHom_to_der (g.comp _)).choose_spec a]
    change (a ⊗ₜ[K] MulOpposite.op (1 : A) - 1 ⊗ₜ[K] MulOpposite.op a) • w = a * w - w * a
    rw [sub_smul, enveloping_smul_def, enveloping_smul_def, mul_one, one_mul]
  · rintro ⟨g, rfl⟩
    refine ⟨g 1, ?_⟩
    ext a
    change a * g 1 - g 1 * a = ((augHom_to_der (g.comp _)).choose : A →ₗ[K] A) a
    rw [(augHom_to_der (g.comp _)).choose_spec a, LinearMap.comp_apply, Submodule.subtype_apply]
    change a * g 1 - g 1 * a = g (a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op a)
    have hmul : (a ⊗ₜ[K] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[K] MulOpposite.op a : A ⊗[K] Aᵐᵒᵖ) =
        (a ⊗ₜ[K] MulOpposite.op (1 : A) - (1 : A) ⊗ₜ[K] MulOpposite.op a) • (1 : A ⊗[K] Aᵐᵒᵖ) := by
      change _ = _ * (1 : A ⊗[K] Aᵐᵒᵖ)
      rw [mul_one]; rfl
    rw [hmul, map_smul, sub_smul, enveloping_smul_def, enveloping_smul_def, mul_one, one_mul]

lemma hochschildExtOne_exists_equiv :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    Nonempty (CategoryTheory.Abelian.Ext regular regular 1 ≃+ OuterDerivations K A) := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  let E := A ⊗[K] Aᵐᵒᵖ
  let regular := ModuleCat.of E A
  let I := LinearMap.ker (envelopingAug K A); let : AddCommGroup I := Submodule.addCommGroup I
  let S : ShortComplex (ModuleCat E) :=
    ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom (envelopingAug K A))
      (by ext z; exact z.2)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
        (LinearMap.exact_subtype_ker_map _)
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (envelopingAug_surjective K A) }
  let δ : (I →ₗ[E] A) →+ Abelian.Ext regular regular 1 :=
    { toFun := fun f => hS.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom f)) (Nat.one_add 0)
      map_zero' := by
        have h0 : (ModuleCat.ofHom (0 : I →ₗ[E] A)) = 0 := rfl
        rw [h0, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
      map_add' := fun f₁ f₂ => by
        have ha : ModuleCat.ofHom (f₁ + f₂) = ModuleCat.ofHom f₁ + ModuleCat.ofHom f₂ := rfl
        rw [ha, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add] }
  have hδ_surj : Function.Surjective δ := by
    intro e
    have hproj : CategoryTheory.Projective S.X₂ :=
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of E E)
    have hzero : (Abelian.Ext.mk₀ S.g).comp e (zero_add 1) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS regular e hzero (Nat.one_add 0)
    obtain ⟨φ, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₁
    exact ⟨φ.hom, rfl⟩
  have hδ_ker : ∀ f : I →ₗ[E] A, δ f = 0 ↔ augKerToDer K A f ∈ innerDerivations K A := by
    intro f
    rw [augKerToDer_mem_inner_iff]
    constructor
    · intro hf
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS regular
        (Abelian.Ext.mk₀ (ModuleCat.ofHom f)) (Nat.one_add 0) hf
      obtain ⟨ψ, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
      refine ⟨ψ.hom, ?_⟩
      change (S.f ≫ ψ).hom = f
      have h1 : Abelian.Ext.mk₀ (S.f ≫ ψ) = Abelian.Ext.mk₀ (ModuleCat.ofHom f) := by
        simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
      have h2 : S.f ≫ ψ = ModuleCat.ofHom f := Abelian.Ext.addEquiv₀.symm.injective h1
      exact congrArg ModuleCat.Hom.hom h2
    · rintro ⟨g, rfl⟩
      change hS.extClass.comp (Abelian.Ext.mk₀ (S.f ≫ ModuleCat.ofHom g)) (Nat.one_add 0) = 0
      rw [← Abelian.Ext.mk₀_comp_mk₀ S.f (ModuleCat.ofHom g),
        ShortComplex.ShortExact.extClass_comp_assoc]
  let π : (I →ₗ[E] A) →+ OuterDerivations K A :=
    (Submodule.mkQ (innerDerivations K A)).toAddMonoidHom.comp (augKerToDer K A)
  have hπ_surj : Function.Surjective π :=
    (Submodule.Quotient.mk_surjective _).comp (augKerToDer_bijective K A).2
  have hker_eq : δ.ker = π.ker := by
    ext f
    simp only [AddMonoidHom.mem_ker, hδ_ker, π, AddMonoidHom.coe_comp, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let e₁ := QuotientAddGroup.quotientKerEquivOfSurjective δ hδ_surj
  let e₂ := QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj
  let e₀ : (I →ₗ[E] A) ⧸ δ.ker ≃+ (I →ₗ[E] A) ⧸ π.ker :=
    QuotientAddGroup.quotientAddEquivOfEq hker_eq
  exact ⟨e₁.symm.trans (e₀.trans e₂)⟩

/-- Additive isomorphism between the first Hochschild cohomology group
`Ext¹_{A ⊗_K Aᵐᵒᵖ}(A, A)` and the space of outer derivations `Der_K(A, A) / InnDer_K(A)`. -/
noncomputable def hochschildExtOneAddEquiv :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    CategoryTheory.Abelian.Ext regular regular 1 ≃+ OuterDerivations K A :=
  (hochschildExtOne_exists_equiv K A).some

/-- First Hochschild cohomology vanishes if and only if every `K`-derivation of `A` is inner. -/
theorem subsingleton_hochschildExtOne_iff :
    (letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
     let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
     Subsingleton (CategoryTheory.Abelian.Ext regular regular 1)) ↔
    (∀ D : algebraDerivations K A, ∃ w : A, ∀ a : A, (D : A →ₗ[K] A) a = a * w - w * a) := by
  let : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  rw [(hochschildExtOneAddEquiv K A).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  refine ⟨fun h D => ?_, fun h D => ?_⟩
  · obtain ⟨w, hw⟩ := h D
    exact ⟨w, fun a => (congrArg (fun E : algebraDerivations K A => (E : A →ₗ[K] A) a) hw).symm⟩
  · obtain ⟨w, hw⟩ := h D
    exact ⟨w, Subtype.ext (LinearMap.ext fun a => (hw a).symm)⟩

/-- First Hochschild cohomology is nontrivial if and only if `A` admits a non-inner
`K`-derivation. -/
theorem nontrivial_hochschildExtOne_iff :
    (letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
     let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
     Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) ↔
    (∃ D : algebraDerivations K A, ∀ w : A, ∃ a : A, (D : A →ₗ[K] A) a ≠ a * w - w * a) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_hochschildExtOne_iff]
  push Not
  rfl

/-- General Frobenius self-injectivity criterion: if a `K`-algebra `A` carries a `K`-linear
functional `λ : A → K` whose left multiplication pairing `b ↦ (a ↦ λ (a * b))` is a bijection
`A → (A →ₗ[K] K)`, then `A` is both left and right self-injective. -/
theorem selfInjective_of_frobeniusForm [FiniteDimensional K A] (lam : A →ₗ[K] K)
    (hnondeg : ∀ b : A, (∀ a : A, lam (a * b) = 0) → b = 0) :
    Module.Injective A A ∧ Module.Injective Aᵐᵒᵖ A := by
  have hinj_field : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
      (f : X →ₗ[K] Y), Function.Injective f → ∀ φ : X →ₗ[K] K,
      ∃ ψ : Y →ₗ[K] K, ∀ x : X, ψ (f x) = φ x := by
    intro X Y _ _ _ _ f hf φ
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
    let e : X ≃ₗ[K] LinearMap.range f := LinearEquiv.ofInjective f hf
    let p : Y →ₗ[K] LinearMap.range f := (LinearMap.range f).projectionOnto Q hQ
    refine ⟨φ.comp (e.symm.toLinearMap.comp p), fun x => ?_⟩
    have hp : p (f x) = ⟨f x, ⟨x, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨f x, ⟨x, rfl⟩⟩
    have he : e.symm ⟨f x, ⟨x, rfl⟩⟩ = x :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    simp [hp, he]
  have hfr_dual : Module.finrank K A = Module.finrank K (A →ₗ[K] K) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hΦL_K : ∃ ΦLK : A →ₗ[K] (A →ₗ[K] K),
      Function.Bijective ΦLK ∧ ∀ (b a : A), ΦLK b a = lam (a * b) := by
    let ΦLK : A →ₗ[K] (A →ₗ[K] K) :=
      { toFun := fun b =>
          { toFun := fun a => lam (a * b)
            map_add' := fun a₁ a₂ => by rw [add_mul, map_add]
            map_smul' := fun c a => by rw [smul_mul_assoc, map_smul]; rfl }
        map_add' := fun b₁ b₂ => by ext a; simp [mul_add]
        map_smul' := fun c b => by
          ext a; change lam (a * (c • b)) = c • lam (a * b)
          rw [mul_smul_comm, map_smul] }
    have hinj : Function.Injective ΦLK := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro b hb
      exact hnondeg b fun a => congrArg (fun g : A →ₗ[K] K => g a) hb
    exact ⟨ΦLK, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_dual).mp
      hinj⟩, fun _ _ => rfl⟩
  obtain ⟨ΦLK, hbijL, hΦLK⟩ := hΦL_K
  let eL : A ≃ₗ[K] (A →ₗ[K] K) := LinearEquiv.ofBijective ΦLK hbijL
  have heL_apply : ∀ b a : A, eL b a = lam (a * b) := hΦLK
  have hnondegR : ∀ a : A, (∀ b : A, lam (a * b) = 0) → a = 0 := by
    intro a ha
    let ev : (A →ₗ[K] K) →ₗ[K] K :=
      { toFun := fun g => g a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev : ev = 0 := by
      ext g
      obtain ⟨b, rfl⟩ := hbijL.2 g
      change ΦLK b a = 0
      rw [hΦLK, ha]
    by_contra hne
    let eSpan := LinearEquiv.toSpanNonzeroSingleton K A a hne
    obtain ⟨ψ, hψ⟩ := hinj_field (Submodule.subtype (K ∙ a)) Subtype.val_injective
      eSpan.symm.toLinearMap
    have h0 := congrArg (fun F : (A →ₗ[K] K) →ₗ[K] K => F ψ) hev
    have h1 : ψ a = 1 := by
      have hpa := hψ (eSpan 1)
      have he1 : (eSpan 1 : A) = a := by simp [eSpan, LinearEquiv.toSpanNonzeroSingleton]
      rw [Submodule.subtype_apply, he1, LinearEquiv.coe_coe, eSpan.symm_apply_apply] at hpa
      exact hpa
    exact one_ne_zero (h1.symm.trans h0)
  have hΦR_K : ∃ ΦRK : A →ₗ[K] (A →ₗ[K] K),
      Function.Bijective ΦRK ∧ ∀ (a b : A), ΦRK a b = lam (a * b) := by
    let ΦRK : A →ₗ[K] (A →ₗ[K] K) :=
      { toFun := fun a =>
          { toFun := fun b => lam (a * b)
            map_add' := fun b₁ b₂ => by rw [mul_add, map_add]
            map_smul' := fun c b => by rw [mul_smul_comm, map_smul]; rfl }
        map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
        map_smul' := fun c a => by
          ext b; change lam ((c • a) * b) = c • lam (a * b)
          rw [smul_mul_assoc, map_smul] }
    have hinj : Function.Injective ΦRK := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      exact hnondegR a fun b => congrArg (fun g : A →ₗ[K] K => g b) ha
    exact ⟨ΦRK, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_dual).mp
      hinj⟩, fun _ _ => rfl⟩
  obtain ⟨ΦRK, hbijR, hΦRK⟩ := hΦR_K
  let eR : A ≃ₗ[K] (A →ₗ[K] K) := LinearEquiv.ofBijective ΦRK hbijR
  constructor
  · refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
    let : Module K X := Module.compHom X (algebraMap K A)
    let : Module K Y := Module.compHom Y (algebraMap K A)
    let fK : X →ₗ[K] Y :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun c x => map_smul f (algebraMap K A c) x }
    let φ : X →ₗ[K] K :=
      { toFun := fun x => lam (g x)
        map_add' := fun x₁ x₂ => by simp
        map_smul' := fun c x => by
          change lam (g (algebraMap K A c • x)) = c • lam (g x)
          rw [map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul] }
    obtain ⟨ψ, hψ⟩ := hinj_field fK hf φ
    let θL : Y → A →ₗ[K] K := fun y =>
      { toFun := fun a => ψ (a • y)
        map_add' := fun a₁ a₂ => by simp [add_smul]
        map_smul' := fun c a => by
          rw [Algebra.smul_def, mul_smul]
          exact map_smul ψ c (a • y) }
    refine ⟨{ toFun := fun y => eL.symm (θL y)
              map_add' := fun y₁ y₂ => eL.injective (by
                rw [map_add, eL.apply_symm_apply, eL.apply_symm_apply, eL.apply_symm_apply]
                ext a; change ψ (a • (y₁ + y₂)) = ψ (a • y₁) + ψ (a • y₂)
                rw [smul_add, map_add])
              map_smul' := fun r y => eL.injective (by
                simp only [RingHom.id_apply, eL.apply_symm_apply]
                ext a
                have h1 := congrArg (fun q : A →ₗ[K] K => q (a * r))
                  (eL.apply_symm_apply (θL y))
                rw [heL_apply, smul_eq_mul, ← mul_assoc, ← heL_apply, h1]
                change ψ (a • (r • y)) = ψ ((a * r) • y)
                rw [mul_smul]) }, fun x => eL.injective (by
      rw [LinearMap.coe_mk, AddHom.coe_mk, eL.apply_symm_apply]
      ext a
      change ψ (a • f x) = eL (g x) a
      rw [← map_smul f a x, show ψ (f (a • x)) = φ (a • x) from hψ (a • x), heL_apply]
      change lam (g (a • x)) = lam (a * g x)
      rw [map_smul, smul_eq_mul])⟩
  · refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
    let : Module K X := Module.compHom X (algebraMap K Aᵐᵒᵖ)
    let : Module K Y := Module.compHom Y (algebraMap K Aᵐᵒᵖ)
    let fK : X →ₗ[K] Y :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun c x => map_smul f (algebraMap K Aᵐᵒᵖ c) x }
    let φ : X →ₗ[K] K :=
      { toFun := fun x => lam (g x)
        map_add' := fun x₁ x₂ => by simp
        map_smul' := fun c x => by
          change lam (g (algebraMap K Aᵐᵒᵖ c • x)) = c • lam (g x)
          rw [map_smul]
          change lam (g x * algebraMap K A c) = c • lam (g x)
          rw [← Algebra.commutes, ← Algebra.smul_def, map_smul] }
    obtain ⟨ψ, hψ⟩ := hinj_field fK hf φ
    let θ : Y → A →ₗ[K] K := fun y =>
      { toFun := fun b => ψ (MulOpposite.op b • y)
        map_add' := fun b₁ b₂ => by rw [MulOpposite.op_add, add_smul, map_add]
        map_smul' := fun c b => by
          change ψ (MulOpposite.op (c • b) • y) = c • ψ (MulOpposite.op b • y)
          rw [Algebra.smul_def, Algebra.commutes, MulOpposite.op_mul, mul_smul]
          exact map_smul ψ c (MulOpposite.op b • y) }
    refine ⟨{ toFun := fun y => eR.symm (θ y)
              map_add' := fun y₁ y₂ => eR.injective (by
                rw [map_add, eR.apply_symm_apply, eR.apply_symm_apply, eR.apply_symm_apply]
                exact LinearMap.ext fun b => by
                  change ψ (MulOpposite.op b • (y₁ + y₂)) =
                    ψ (MulOpposite.op b • y₁) + ψ (MulOpposite.op b • y₂)
                  rw [smul_add, map_add])
              map_smul' := fun r y => eR.injective (by
                change eR (eR.symm (θ (r • y))) = eR (r • eR.symm (θ y))
                rw [eR.apply_symm_apply]
                ext b
                have h1 := congrArg (fun q : A →ₗ[K] K => q (r.unop * b))
                  (eR.apply_symm_apply (θ y))
                have heR : ∀ x z : A, eR x z = lam (x * z) := hΦRK
                rw [heR, MulOpposite.smul_eq_mul_unop, mul_assoc, ← heR, h1]
                change ψ (MulOpposite.op b • (r • y)) = ψ (MulOpposite.op (r.unop * b) • y)
                rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop]) }, fun x => eR.injective (by
      change eR (eR.symm (θ (f x))) = eR (g x)
      rw [eR.apply_symm_apply]
      ext b
      have heR : ∀ z w : A, eR z w = lam (z * w) := hΦRK
      rw [heR]
      change ψ (MulOpposite.op b • f x) = lam (g x * b)
      rw [← map_smul f, show ψ (f (MulOpposite.op b • x)) = φ (MulOpposite.op b • x) from hψ _]
      change lam (g (MulOpposite.op b • x)) = lam (g x * b)
      rw [map_smul]; rfl)⟩

lemma not_isSemisimpleRing_of_isLocal_of_nilpotent {R : Type} [Ring R] [IsLocalRing R]
    {y : R} (hy : y ≠ 0) (hnil : ¬ IsUnit y) : ¬ IsSemisimpleRing R := by
  intro hss
  have hcomp : ComplementedLattice (Submodule R R) := inferInstance
  obtain ⟨Q, hQ⟩ := hcomp.exists_isCompl (Submodule.span R {y})
  have htop : (1 : R) ∈ Submodule.span R {y} ⊔ Q := hQ.sup_eq_top.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at htop
  obtain ⟨p, hp, q, hq, hpq⟩ := htop
  rw [Submodule.mem_span_singleton] at hp
  obtain ⟨r, rfl⟩ := hp
  have hnp : ¬ IsUnit (r * y) := fun hu => by
    obtain ⟨u, hu'⟩ := hu
    let s : R := ↑u⁻¹ * r
    have hsy : s * y = 1 := by change ↑u⁻¹ * r * y = 1; rw [mul_assoc, ← hu', Units.inv_mul]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one
        (show y * s + (1 - y * s) = 1 from add_sub_cancel _ _) with hv | hw
    · obtain ⟨v, hv'⟩ := hv
      have hsr : y * (s * ↑v⁻¹) = 1 := by rw [← mul_assoc, ← hv', Units.mul_inv]
      have heq : s = s * ↑v⁻¹ := by
        calc s = s * (y * (s * ↑v⁻¹)) := by rw [hsr, mul_one]
          _ = s * y * (s * ↑v⁻¹) := by rw [← mul_assoc]
          _ = s * ↑v⁻¹ := by rw [hsy, one_mul]
      exact hnil ⟨⟨y, s, by rwa [heq], hsy⟩, rfl⟩
    · obtain ⟨w, hw'⟩ := hw
      have hs0 : s * (1 - y * s) = 0 := by
        rw [mul_sub, mul_one, ← mul_assoc, hsy, one_mul, sub_self]
      have hs0' : s = 0 := by
        calc s = s * ((1 - y * s) * ↑w⁻¹) := by rw [← hw', Units.mul_inv, mul_one]
          _ = s * (1 - y * s) * ↑w⁻¹ := by rw [← mul_assoc]
          _ = 0 := by rw [hs0, zero_mul]
      rw [hs0', zero_mul] at hsy
      exact zero_ne_one hsy
  have hqu : IsUnit q := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hpq with h | h
    · exact False.elim (hnp h)
    · exact h
  obtain ⟨u, rfl⟩ := hqu
  have h1Q : (1 : R) ∈ Q := by simpa using Q.smul_mem (↑u⁻¹ : R) hq
  have hyQ : y ∈ Q := by simpa using Q.smul_mem y h1Q
  have hy0 : y ∈ Submodule.span R {y} ⊓ Q := ⟨Submodule.mem_span_singleton_self y, hyQ⟩
  rw [hQ.inf_eq_bot, Submodule.mem_bot] at hy0
  exact hy hy0

end HochschildExt1

/-! ### Section 2: Arithmetic of `𝔽_{2^d}` (Frobenius Powers, Trace, and the `𝔽₈`-Kernel) -/

section GaloisField2

instance factPrimeTwo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- Iterated Frobenius map `u ↦ u^{2^m}` on `GaloisField 2 d`. -/
noncomputable def frobPow {d : ℕ} (u : GaloisField 2 d) (m : ℕ) : GaloisField 2 d :=
  u ^ (2 ^ m)

private lemma gf2_add_self {d : ℕ} (u : GaloisField 2 d) : u + u = 0 :=
  CharTwo.add_self_eq_zero u

private lemma gf2_neg {d : ℕ} (u : GaloisField 2 d) : -u = u :=
  CharTwo.neg_eq u

private lemma gf2_sub {d : ℕ} (u v : GaloisField 2 d) : u - v = u + v := by
  rw [sub_eq_add_neg, gf2_neg]

private lemma frobPow_zero {d : ℕ} (u : GaloisField 2 d) : frobPow u 0 = u := by
  simp [frobPow]

private lemma frobPow_one {d : ℕ} (u : GaloisField 2 d) : frobPow u 1 = u ^ 2 := by
  simp [frobPow]

private lemma frobPow_two {d : ℕ} (u : GaloisField 2 d) : frobPow u 2 = u ^ 4 := by
  simp [frobPow]

private lemma frobPow_succ {d : ℕ} (u : GaloisField 2 d) (m : ℕ) :
    frobPow u (m + 1) = (frobPow u m) ^ 2 := by
  simp [frobPow, pow_succ, pow_mul]

private lemma frobPow_add_exp {d : ℕ} (u : GaloisField 2 d) (m n : ℕ) :
    frobPow (frobPow u m) n = frobPow u (m + n) := by
  simp [frobPow, ← pow_mul, ← pow_add]

private lemma frobPow_map_add {d : ℕ} (u v : GaloisField 2 d) (m : ℕ) :
    frobPow (u + v) m = frobPow u m + frobPow v m := by
  induction m with
  | zero => simp [frobPow]
  | succ k ih => rw [frobPow_succ, ih, add_pow_char, ← frobPow_succ, ← frobPow_succ]

private lemma frobPow_map_mul {d : ℕ} (u v : GaloisField 2 d) (m : ℕ) :
    frobPow (u * v) m = frobPow u m * frobPow v m :=
  mul_pow u v (2 ^ m)

private lemma frobPow_map_zero {d : ℕ} (m : ℕ) : frobPow (0 : GaloisField 2 d) m = 0 :=
  zero_pow (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m))

private lemma frobPow_map_one {d : ℕ} (m : ℕ) : frobPow (1 : GaloisField 2 d) m = 1 :=
  one_pow _

private lemma frobPow_eq_zero {d : ℕ} {u : GaloisField 2 d} {m : ℕ} :
    frobPow u m = 0 ↔ u = 0 :=
  pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m))

private lemma frobPow_injective {d : ℕ} (m : ℕ) :
    Function.Injective (fun u : GaloisField 2 d => frobPow u m) := by
  intro u v h
  have h0 : frobPow u m = frobPow v m := h
  have : frobPow (u + v) m = 0 := by rw [frobPow_map_add, h0, gf2_add_self]
  have huv := frobPow_eq_zero.mp this
  calc u = u + v + v := by rw [add_assoc, gf2_add_self, add_zero]
    _ = v := by rw [huv, zero_add]

private lemma frobPow_card {d : ℕ} (hd : d ≠ 0) (u : GaloisField 2 d) :
    frobPow u d = u := by
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd]
  change u ^ (2 ^ d) = u
  rw [← hcard]
  exact FiniteField.pow_card u

private lemma frobPow_surjective {d : ℕ} (_hd : d ≠ 0) (m : ℕ) :
    Function.Surjective (fun u : GaloisField 2 d => frobPow u m) :=
  Finite.injective_iff_surjective.mp (frobPow_injective m)

private lemma frobPow_add_period {d : ℕ} (hd : d ≠ 0) (u : GaloisField 2 d) (m : ℕ) :
    frobPow u (d + m) = frobPow u m := by
  rw [← frobPow_add_exp, frobPow_card hd]

private lemma frobPow_mod {d : ℕ} (hd : d ≠ 0) (u : GaloisField 2 d) (m : ℕ) :
    frobPow u m = frobPow u (m % d) := by
  have hm : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  conv_lhs => rw [hm]
  induction m / d with
  | zero => simp
  | succ q ih =>
    rw [show d * (q + 1) + m % d = d + (d * q + m % d) by ring, frobPow_add_period hd, ih]

private lemma sq_eq_self_iff {d : ℕ} {u : GaloisField 2 d} :
    u ^ 2 = u ↔ u = 0 ∨ u = 1 := by
  constructor
  · intro h
    have : u * (u + 1) = 0 := by rw [mul_add, ← sq, h, mul_one, gf2_add_self]
    rcases mul_eq_zero.mp this with rfl | h1
    · exact Or.inl rfl
    · right
      calc u = u + 1 + 1 := by rw [add_assoc, gf2_add_self, add_zero]
        _ = 1 := by rw [h1, zero_add]
  · rintro (rfl | rfl) <;> simp

private lemma add_sq_eq_zero_iff {d : ℕ} {u : GaloisField 2 d} :
    u + u ^ 2 = 0 ↔ u = 0 ∨ u = 1 := by
  rw [← sq_eq_self_iff]
  constructor <;> intro h
  · calc u ^ 2 = u + (u + u ^ 2) := by rw [← add_assoc, gf2_add_self, zero_add]
      _ = u := by rw [h, add_zero]
  · rw [h, gf2_add_self]

private lemma zmod2_smul_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (c : ZMod 2) (m : M) : c • m = if c = 0 then 0 else m := by
  fin_cases c
  · change (0 : ZMod 2) • m = if (0 : ZMod 2) = 0 then 0 else m; simp
  · change (1 : ZMod 2) • m = if (1 : ZMod 2) = 0 then 0 else m; simp

noncomputable def frobTrace (d : ℕ) (u : GaloisField 2 d) : GaloisField 2 d :=
  ∑ r ∈ Finset.range d, frobPow u r

private lemma frobTrace_add {d : ℕ} (u v : GaloisField 2 d) :
    frobTrace d (u + v) = frobTrace d u + frobTrace d v := by
  simp [frobTrace, frobPow_map_add, Finset.sum_add_distrib]

private lemma frobTrace_zero (d : ℕ) : frobTrace d 0 = 0 := by
  simp [frobTrace, frobPow_map_zero]

private lemma frobTrace_one (d : ℕ) : frobTrace d 1 = (d : GaloisField 2 d) := by
  simp [frobTrace, frobPow_map_one]

private lemma frobTrace_sq {d : ℕ} (hd : d ≠ 0) (u : GaloisField 2 d) :
    (frobTrace d u) ^ 2 = frobTrace d u := by
  have h1 : (frobTrace d u) ^ 2 = ∑ r ∈ Finset.range d, frobPow u (r + 1) := by
    rw [frobTrace, ← frobPow_one, show ∀ s : GaloisField 2 d, frobPow s 1 = s ^ 2 from
      fun _ => frobPow_one _]
    induction d with
    | zero => exact False.elim (hd rfl)
    | succ n =>
      have : ∀ k : ℕ, (∑ r ∈ Finset.range k, frobPow u r) ^ 2 =
          ∑ r ∈ Finset.range k, frobPow u (r + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, add_pow_char, ih, ← frobPow_succ, Finset.sum_range_succ]
      exact this (n + 1)
  rw [h1]
  rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨n, rfl⟩
  rw [Finset.sum_range_succ, frobPow_card hd, frobTrace, Finset.sum_range_succ', frobPow_zero]

private lemma frobTrace_add_sq {d : ℕ} (hd : d ≠ 0) (u : GaloisField 2 d) :
    frobTrace d (u + u ^ 2) = 0 := by
  rw [frobTrace_add]
  have : frobTrace d (u ^ 2) = (frobTrace d u) ^ 2 := by
    simp only [frobTrace, ← frobPow_one, frobPow_add_exp]
    have : ∀ k : ℕ, (∑ r ∈ Finset.range k, frobPow u r) ^ 2 =
        ∑ r ∈ Finset.range k, frobPow u (1 + r) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_pow_char, ih, ← frobPow_succ,
          Finset.sum_range_succ (fun r => frobPow u (1 + r)) m, add_comm m 1]
    exact (this d).symm
  rw [this, frobTrace_sq hd, gf2_add_self]

private lemma frobTrace_eq_zero_or_one {d : ℕ} (hd : d ≠ 0) (u : GaloisField 2 d) :
    frobTrace d u = 0 ∨ frobTrace d u = 1 :=
  sq_eq_self_iff.mp (frobTrace_sq hd u)

open scoped Classical in
lemma frobTraceZMod_map_add (d : ℕ) (u v : GaloisField 2 d) :
    (if frobTrace d (u + v) = 0 then (0 : ZMod 2) else 1) =
      (if frobTrace d u = 0 then 0 else 1) + (if frobTrace d v = 0 then 0 else 1) := by
  by_cases hd : d = 0
  · subst hd; simp [frobTrace]
  · rw [frobTrace_add]
    rcases frobTrace_eq_zero_or_one hd u with hu | hu <;>
      rcases frobTrace_eq_zero_or_one hd v with hv | hv <;>
      simp [hu, hv, gf2_add_self, CharTwo.add_self_eq_zero (1 : ZMod 2)]

open scoped Classical in
lemma frobTraceZMod_map_smul (d : ℕ) (c : ZMod 2) (u : GaloisField 2 d) :
    (if frobTrace d (c • u) = 0 then (0 : ZMod 2) else 1) =
      c • (if frobTrace d u = 0 then (0 : ZMod 2) else 1) := by
  rw [zmod2_smul_eq, zmod2_smul_eq]
  by_cases hc : c = 0 <;> simp [hc, frobTrace_zero]

open scoped Classical in
noncomputable def frobTraceZMod (d : ℕ) : GaloisField 2 d →ₗ[ZMod 2] ZMod 2 where
  toFun u := if frobTrace d u = 0 then 0 else 1
  map_add' := frobTraceZMod_map_add d
  map_smul' := frobTraceZMod_map_smul d

private lemma frobTraceZMod_eq_zero_iff {d : ℕ} (u : GaloisField 2 d) :
    frobTraceZMod d u = 0 ↔ frobTrace d u = 0 := by
  classical
  simp [frobTraceZMod]

private lemma frobTrace_surjective {d : ℕ} (hd : d ≠ 0) :
    ∃ θ : GaloisField 2 d, frobTrace d θ = 1 := by
  classical
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  let P : (GaloisField 2 d)[X] := ∑ r ∈ Finset.range d, X ^ (2 ^ r)
  rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨n, rfl⟩
  have hdeg : P.natDegree ≤ 2 ^ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (GaloisField 2 (n + 1))[X] => q.coeff 1) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single 0] at hc
    · exact one_ne_zero hc
    · intro r _ hr
      have : 1 ≠ 2 ^ r := ne_of_lt (Nat.one_lt_two_pow hr)
      simp [this]
    · simp
  have hlt : P.roots.toFinset.card < Fintype.card (GaloisField 2 (n + 1)) := by
    have hcard : Fintype.card (GaloisField 2 (n + 1)) = 2 ^ (n + 1) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n + 1) hd]
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 ^ n := hdeg
      _ < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
      _ = Fintype.card (GaloisField 2 (n + 1)) := hcard.symm
  have hne_univ : P.roots.toFinset ≠ Finset.univ := fun he => by
    rw [he, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨θ, _, hθ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show P.roots.toFinset.card < (Finset.univ : Finset (GaloisField 2 (n + 1))).card by
      rwa [Finset.card_univ])
  have hev : P.eval θ ≠ 0 := by
    intro h0
    exact hθ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr h0))
  have heq : P.eval θ = frobTrace (n + 1) θ := by
    simp [P, frobTrace, frobPow, Polynomial.eval_finsetSum]
  rw [heq] at hev
  exact ⟨θ, (frobTrace_eq_zero_or_one hd θ).resolve_left hev⟩

private noncomputable def artinSchreierMap (d : ℕ) :
    GaloisField 2 d →ₗ[ZMod 2] GaloisField 2 d where
  toFun u := u + u ^ 2
  map_add' u v := by
    rw [add_pow_char]
    abel
  map_smul' c u := by
    rw [zmod2_smul_eq, RingHom.id_apply, zmod2_smul_eq]
    split_ifs <;> simp

private lemma exists_add_sq_eq_iff {d : ℕ} (hd : d ≠ 0) (a : GaloisField 2 d) :
    (∃ u : GaloisField 2 d, u + u ^ 2 = a) ↔ frobTrace d a = 0 := by
  have hle : LinearMap.range (artinSchreierMap d) ≤ LinearMap.ker (frobTraceZMod d) := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, frobTraceZMod_eq_zero_iff]
    exact frobTrace_add_sq hd u
  have hker_as : Module.finrank (ZMod 2) (LinearMap.ker (artinSchreierMap d)) = 1 := by
    have heq : LinearMap.ker (artinSchreierMap d) = (ZMod 2) ∙ (1 : GaloisField 2 d) := by
      ext u
      simp only [LinearMap.mem_ker, artinSchreierMap, LinearMap.coe_mk, AddHom.coe_mk,
        add_sq_eq_zero_iff, Submodule.mem_span_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · rintro ⟨c, rfl⟩
        rw [zmod2_smul_eq]; split_ifs <;> simp
    rw [heq, finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 d) ≠ 0)]
  have hrange_tr : Module.finrank (ZMod 2) (LinearMap.range (frobTraceZMod d)) = 1 := by
    have htop : LinearMap.range (frobTraceZMod d) = ⊤ := by
      classical
      rw [Submodule.eq_top_iff']
      intro c
      obtain ⟨θ, hθ⟩ := frobTrace_surjective hd
      by_cases hc : c = 0
      · subst hc; exact ⟨0, by simp [frobTraceZMod, frobTrace_zero]⟩
      · have hc1 : c = 1 := by
          fin_cases c
          · exact False.elim (hc rfl)
          · rfl
        subst hc1; exact ⟨θ, by simp [frobTraceZMod, hθ]⟩
    rw [htop, finrank_top, Module.finrank_self]
  have hfr_eq : Module.finrank (ZMod 2) (LinearMap.range (artinSchreierMap d)) =
      Module.finrank (ZMod 2) (LinearMap.ker (frobTraceZMod d)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (artinSchreierMap d)
    have h2 := LinearMap.finrank_range_add_finrank_ker (frobTraceZMod d)
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfr_eq
  rw [← frobTraceZMod_eq_zero_iff, ← LinearMap.mem_ker, ← heq, LinearMap.mem_range]
  rfl

/-- The `𝔽₂`-subspace `{b ∈ 𝔽_{2^d} : b + b² + b⁴ = 0}` governing the `3 ∣ d` outer derivations. -/
private noncomputable def f8TraceKer (d : ℕ) : Submodule (ZMod 2) (GaloisField 2 d) where
  carrier := {b | b + b ^ 2 + b ^ 4 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b) + (a + b) ^ 2 + (a + b) ^ 4 = 0
    have h4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := frobPow_map_add a b 2
    rw [add_pow_char, h4]
    calc a + b + (a ^ 2 + b ^ 2) + (a ^ 4 + b ^ 4)
        = (a + a ^ 2 + a ^ 4) + (b + b ^ 2 + b ^ 4) := by abel
      _ = 0 := by rw [ha, hb, add_zero]
  smul_mem' c b hb := by
    rw [zmod2_smul_eq]
    split_ifs
    · simp
    · exact hb

private lemma f8TraceKer_frobPow3 {d : ℕ} {b : GaloisField 2 d} (hb : b ∈ f8TraceKer d) :
    frobPow b 3 = b := by
  have h0 : b + b ^ 2 + b ^ 4 = 0 := hb
  have hsq : b ^ 2 + b ^ 4 + b ^ 8 = 0 := by
    have := congrArg (fun z : GaloisField 2 d => z ^ 2) h0
    simp only [add_pow_char, zero_pow (by omega : 2 ≠ 0), ← pow_mul] at this
    exact this
  have hsum : b + b ^ 8 = 0 := by
    calc b + b ^ 8 = (b + b ^ 2 + b ^ 4) + (b ^ 2 + b ^ 4 + b ^ 8) := by
          have h2 := gf2_add_self (b ^ 2)
          have h4 := gf2_add_self (b ^ 4)
          calc b + b ^ 8 = b + (b ^ 2 + b ^ 2) + (b ^ 4 + b ^ 4) + b ^ 8 := by
                rw [h2, h4, add_zero, add_zero]
            _ = (b + b ^ 2 + b ^ 4) + (b ^ 2 + b ^ 4 + b ^ 8) := by abel
      _ = 0 := by rw [h0, hsq, add_zero]
  change b ^ 8 = b
  calc b ^ 8 = b + (b + b ^ 8) := by rw [← add_assoc, gf2_add_self, zero_add]
    _ = b := by rw [hsum, add_zero]

private lemma frobPow_eq_self_of_not_three_dvd {d : ℕ} (hd : d ≠ 0) (h3 : ¬ 3 ∣ d)
    {b : GaloisField 2 d} (hb8 : frobPow b 3 = b) : b ^ 2 = b := by
  have h3m : ∀ k : ℕ, frobPow b (3 * k) = b := by
    intro k
    induction k with
    | zero => exact frobPow_zero b
    | succ q ih => rw [Nat.mul_succ, add_comm, ← frobPow_add_exp, hb8, ih]
  have hdm : ∀ k : ℕ, frobPow b (d * k) = b := by
    intro k
    induction k with
    | zero => exact frobPow_zero b
    | succ q ih => rw [Nat.mul_succ, add_comm, ← frobPow_add_exp, frobPow_card hd, ih]
  have hrem : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hrem with hr | hr
  · have heq : d = 3 * (d / 3) + 1 := by omega
    have h1 : b ^ (2 ^ d) = b := frobPow_card hd b
    have h2 : frobPow b (3 * (d / 3) + 1) = b := by change b ^ (2 ^ _) = b; rwa [← heq]
    rwa [← frobPow_add_exp, h3m, frobPow_one] at h2
  · have heq : d * 2 = 3 * (2 * (d / 3) + 1) + 1 := by omega
    have h1 := hdm 2
    conv_lhs at h1 => rw [heq, ← frobPow_add_exp, h3m, frobPow_one]
    exact h1

private lemma finrank_f8TraceKer {d : ℕ} (hd : d ≠ 0) :
    Module.finrank (ZMod 2) (f8TraceKer d) = if 3 ∣ d then 2 else 0 := by
  split_ifs with h3
  · rcases h3 with ⟨k, rfl⟩
    have hk : 0 < k := by omega
    let : Fintype (GaloisField 2 (3 * k)) := Fintype.ofFinite _
    let : Fintype (f8TraceKer (3 * k)) := Fintype.ofFinite _
    let P : (GaloisField 2 (3 * k))[X] := X ^ 4 + X ^ 2 + X
    have hc4 : P.coeff 4 = 1 := by
      simp [P, Polynomial.coeff_X]
    have hPne : P ≠ 0 := fun h0 => one_ne_zero (hc4.symm.trans (by simp [h0]))
    have hdegP : P.natDegree = 4 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (hc4.symm ▸ one_ne_zero))
      refine Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le ?_ ?_) ?_ <;> simp
    have hdvd1 : P ∣ (X ^ 8 + X : (GaloisField 2 (3 * k))[X]) := by
      refine ⟨X ^ 4 + X ^ 2 + X + 1, ?_⟩
      have hring : (X ^ 4 + X ^ 2 + X : (GaloisField 2 (3 * k))[X]) * (X ^ 4 + X ^ 2 + X + 1) =
          X ^ 8 + X + 2 * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) := by ring
      have h2 : (2 : (GaloisField 2 (3 * k))[X]) = 0 := CharP.cast_eq_zero _ 2
      rw [h2, zero_mul, add_zero] at hring
      exact hring.symm
    have h7dvd : 7 ∣ 2 ^ (3 * k) - 1 := by
      have : ∀ m : ℕ, 7 ∣ 2 ^ (3 * m) - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ q ih =>
          rcases ih with ⟨t, ht⟩
          refine ⟨8 * t + 1, ?_⟩
          have hpos : 1 ≤ 2 ^ (3 * q) := Nat.one_le_two_pow
          have hpow : 2 ^ (3 * (q + 1)) = 8 * 2 ^ (3 * q) := by ring
          omega
      exact this k
    have hdvd2 : (X ^ 8 + X : (GaloisField 2 (3 * k))[X]) ∣ X ^ (2 ^ (3 * k)) + X := by
      rcases h7dvd with ⟨m, hm⟩
      have hdvd7 : (X ^ 7 + 1 : (GaloisField 2 (3 * k))[X]) ∣ X ^ (7 * m) + 1 := by
        have hsub : (X ^ 7 - 1 : (GaloisField 2 (3 * k))[X]) ∣ (X ^ 7) ^ m - 1 :=
          sub_one_dvd_pow_sub_one (X ^ 7) m
        have hch : ∀ a : (GaloisField 2 (3 * k))[X], a - 1 = a + 1 := fun a => by
          rw [sub_eq_add_neg, CharTwo.neg_eq]
        rw [hch, hch, ← pow_mul] at hsub
        exact hsub
      have hmul := mul_dvd_mul_left (X : (GaloisField 2 (3 * k))[X]) hdvd7
      have heq1 : (X : (GaloisField 2 (3 * k))[X]) * (X ^ 7 + 1) = X ^ 8 + X := by ring
      have heq2 : (X : (GaloisField 2 (3 * k))[X]) * (X ^ (7 * m) + 1) =
          X ^ (2 ^ (3 * k)) + X := by
        have hpos : 1 ≤ 2 ^ (3 * k) := Nat.one_le_two_pow
        have hexp : 7 * m + 1 = 2 ^ (3 * k) := by omega
        rw [mul_add, mul_one, ← pow_succ', hexp]
      rwa [heq1, heq2] at hmul
    have hdvd : P ∣ X ^ (2 ^ (3 * k)) - X := by
      have hch : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]) =
          X ^ (2 ^ (3 * k)) + X := by rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [hch]
      exact dvd_trans hdvd1 hdvd2
    have hcardF : Fintype.card (GaloisField 2 (3 * k)) = 2 ^ (3 * k) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (3 * k) hd]
    have hnodup : P.roots.Nodup := by
      refine Polynomial.nodup_roots (Separable.of_dvd
        (galois_poly_separable 2 (2 ^ (3 * k)) (dvd_pow_self 2 hd)) hdvd)
    classical
    have hrcard : P.roots.toFinset.card = 4 := by
      have hQne : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]) ≠ 0 := by
        rw [← hcardF]
        exact FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card
      obtain ⟨R, hQR⟩ := hdvd
      have hRne : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hQne)
      have hQroots : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]).roots.card =
          2 ^ (3 * k) := by
        have hnodQ : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]).roots.Nodup :=
          Polynomial.nodup_roots (galois_poly_separable 2 (2 ^ (3 * k)) (dvd_pow_self 2 hd))
        rw [← Multiset.toFinset_card_of_nodup hnodQ]
        have huniv : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]).roots.toFinset =
            Finset.univ := by
          ext x
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Finset.mem_univ,
            ← hcardF, FiniteField.pow_card, sub_self]
        rw [huniv, Finset.card_univ, hcardF]
      have hdegQR : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]).natDegree =
          P.natDegree + R.natDegree := by
        rw [hQR, Polynomial.natDegree_mul hPne hRne]
      have hdegQ : (X ^ (2 ^ (3 * k)) - X : (GaloisField 2 (3 * k))[X]).natDegree =
          2 ^ (3 * k) := by
        rw [← hcardF, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow _
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card
      have hcardPR : (P * R).roots.card = P.roots.card + R.roots.card := by
        rw [Polynomial.roots_mul (hQR ▸ hQne), Multiset.card_add]
      have hleP : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      have hleR : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
      rw [← hQR, hQroots] at hcardPR
      rw [hdegQ] at hdegQR
      rw [Multiset.toFinset_card_of_nodup hnodup]
      omega
    have hset : (Finset.univ.filter fun b : GaloisField 2 (3 * k) => b ∈ f8TraceKer (3 * k)) =
        P.roots.toFinset := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
        Polynomial.mem_roots hPne, Polynomial.IsRoot, P, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      change b + b ^ 2 + b ^ 4 = 0 ↔ b ^ 4 + b ^ 2 + b = 0
      constructor <;> intro h <;> (convert h using 1; abel)
    have hcardW : Fintype.card (f8TraceKer (3 * k)) = 2 ^ 2 := by
      refine (Fintype.card_of_subtype P.roots.toFinset fun b => ?_).trans hrcard
      have h := Finset.ext_iff.mp hset b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.symm
    have hmod := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := f8TraceKer (3 * k))
    rw [Nat.card_eq_fintype_card, hcardW, Nat.card_eq_fintype_card, ZMod.card 2] at hmod
    exact Nat.pow_right_injective (by omega) hmod.symm
  · have hbot : f8TraceKer d = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro b hb
      have hsq := frobPow_eq_self_of_not_three_dvd hd h3 (f8TraceKer_frobPow3 hb)
      have h4 : b ^ 4 = b := by
        calc b ^ 4 = (b ^ 2) ^ 2 := by ring
          _ = b := by rw [hsq, hsq]
      have h0 : b + b ^ 2 + b ^ 4 = 0 := hb
      rwa [hsq, h4, gf2_add_self, zero_add] at h0
    rw [hbot, finrank_bot]

private noncomputable def tailFrobSum (d : ℕ) (b : GaloisField 2 d) : GaloisField 2 d :=
  ∑ r ∈ Finset.Ico 3 d, frobPow b r

private lemma frobPow_three_mul_add {d : ℕ} {b : GaloisField 2 d} (hb8 : frobPow b 3 = b)
    (q r : ℕ) : frobPow b (3 * q + r) = frobPow b r := by
  induction q with
  | zero => simp
  | succ q' ih =>
    rw [show 3 * (q' + 1) + r = 3 + (3 * q' + r) by ring, ← frobPow_add_exp, hb8, ih]

private lemma sum_Ico_three_mul_frobPow {d : ℕ} {b : GaloisField 2 d} (hb8 : frobPow b 3 = b) :
    ∀ m : ℕ, 1 ≤ m →
      (∑ r ∈ Finset.Ico 3 (3 * m), frobPow b r) =
        ((m - 1 : ℕ) : GaloisField 2 d) * (b + b ^ 2 + b ^ 4) := by
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero => simp
  | succ s ih =>
    have hsplit : Finset.Ico 3 (3 * (1 + (s + 1))) =
        Finset.Ico 3 (3 * (1 + s)) ∪ {3 * (1 + s), 3 * (1 + s) + 1, 3 * (1 + s) + 2} := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ico 3 (3 * (1 + s)))
        {3 * (1 + s), 3 * (1 + s) + 1, 3 * (1 + s) + 2} := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj, ih (by omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
    have h0 := frobPow_three_mul_add hb8 (1 + s) 0
    rw [add_zero, frobPow_zero] at h0
    rw [h0, frobPow_three_mul_add hb8 (1 + s) 1, frobPow_three_mul_add hb8 (1 + s) 2,
      frobPow_one, frobPow_two]
    simp only [show 1 + (s + 1) - 1 = s + 1 by omega, show 1 + s - 1 = s by omega,
      Nat.cast_succ, add_mul, one_mul, add_assoc]

private lemma tailFrobSum_add_sq {d : ℕ} (hd : 3 ≤ d) (b : GaloisField 2 d) :
    tailFrobSum d b + (tailFrobSum d b) ^ 2 = frobPow b 3 + frobPow b d := by
  have haux : ∀ m : ℕ,
      (∑ r ∈ Finset.Ico 3 (3 + m), frobPow b r) +
        (∑ r ∈ Finset.Ico 3 (3 + m), frobPow b r) ^ 2 =
      frobPow b 3 + frobPow b (3 + m) := by
    intro m
    induction m with
    | zero => simp [gf2_add_self]
    | succ k ih =>
      have hstep : 3 + (k + 1) = 3 + k + 1 := by omega
      rw [hstep, Finset.sum_Ico_succ_top (by omega : 3 ≤ 3 + k), add_pow_char, ← frobPow_succ]
      calc (∑ r ∈ Finset.Ico 3 (3 + k), frobPow b r) + frobPow b (3 + k) +
              ((∑ r ∈ Finset.Ico 3 (3 + k), frobPow b r) ^ 2 + frobPow b (3 + k + 1))
          = ((∑ r ∈ Finset.Ico 3 (3 + k), frobPow b r) +
              (∑ r ∈ Finset.Ico 3 (3 + k), frobPow b r) ^ 2) +
              frobPow b (3 + k) + frobPow b (3 + k + 1) := by abel
        _ = ((frobPow b 3 + frobPow b (3 + k)) + frobPow b (3 + k)) +
              frobPow b (3 + k + 1) := by rw [ih]
        _ = frobPow b 3 + (frobPow b (3 + k) + frobPow b (3 + k)) +
              frobPow b (3 + k + 1) := by rw [add_assoc (frobPow b 3)]
        _ = frobPow b 3 + frobPow b (3 + k + 1) := by rw [gf2_add_self, add_zero]
        _ = frobPow b 3 + frobPow b (3 + (k + 1)) := by rw [hstep]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact haux m

private lemma tailFrobSum_eq_zero_of_mem_f8TraceKer {d : ℕ} (hd : 3 ≤ d)
    {b : GaloisField 2 d} (hb : b ∈ f8TraceKer d) : tailFrobSum d b = 0 := by
  have hb8 := f8TraceKer_frobPow3 hb
  by_cases h3 : 3 ∣ d
  · rcases h3 with ⟨k, rfl⟩
    have h := sum_Ico_three_mul_frobPow hb8 k (by omega)
    have h0 : b + b ^ 2 + b ^ 4 = 0 := hb
    rw [h0, mul_zero] at h
    exact h
  · have hsq := frobPow_eq_self_of_not_three_dvd (by omega) h3 hb8
    have h4 : b ^ 4 = b := by calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = b := by rw [hsq, hsq]
    have h0 : b + b ^ 2 + b ^ 4 = 0 := hb
    rw [hsq, h4, gf2_add_self, zero_add] at h0
    simp [h0, tailFrobSum, frobPow_map_zero]

private lemma tailFrobSum_eq_zero_of_even_iff {d : ℕ} (hd : 4 ≤ d) (heven : Even d)
    (b : GaloisField 2 d) : tailFrobSum d b = 0 ↔ b ∈ f8TraceKer d := by
  have hd0 : d ≠ 0 := by omega
  refine ⟨fun hs => ?_, tailFrobSum_eq_zero_of_mem_f8TraceKer (by omega)⟩
  have hb8 : frobPow b 3 = b := by
    have h := tailFrobSum_add_sq (by omega) b
    rw [hs, zero_pow (by omega), add_zero, frobPow_card hd0] at h
    calc frobPow b 3 = frobPow b 3 + b + b := by rw [add_assoc, gf2_add_self, add_zero]
      _ = b := by rw [h.symm, zero_add]
  by_cases h3 : 3 ∣ d
  · rcases h3 with ⟨k, rfl⟩
    have hkeven : Even k := by
      rcases heven with ⟨q, hq⟩
      exact ⟨q - k, by omega⟩
    have hk1 : ((k - 1 : ℕ) : GaloisField 2 (3 * k)) = 1 := by
      rcases hkeven with ⟨q, rfl⟩
      have hq : q + q - 1 = 2 * (q - 1) + 1 := by omega
      rw [hq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero _ 2, zero_mul, zero_add, Nat.cast_one]
    have h := sum_Ico_three_mul_frobPow hb8 k (by omega)
    rw [hk1, one_mul] at h
    exact h.symm.trans hs
  · have hsq := frobPow_eq_self_of_not_three_dvd hd0 h3 hb8
    rcases sq_eq_self_iff.mp hsq with rfl | rfl
    · exact (f8TraceKer d).zero_mem
    · exfalso
      have hone : tailFrobSum d 1 = ((d - 3 : ℕ) : GaloisField 2 d) := by
        simp [tailFrobSum, frobPow_map_one]
      rcases heven with ⟨q, rfl⟩
      have hq : q + q - 3 = 2 * (q - 2) + 1 := by omega
      rw [hone, hq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero _ 2, zero_mul, zero_add,
        Nat.cast_one] at hs
      exact one_ne_zero hs

private lemma oddFrobSum_f8TraceKer {d : ℕ} (hd : 3 ≤ d) {b : GaloisField 2 d}
    (hb : b ∈ f8TraceKer d) :
    (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1), frobPow b (d + 1 - s)) + b ^ 4 =
      if Even d then b ^ 2 else 0 := by
  have hb8 := f8TraceKer_frobPow3 hb
  have h3m : ∀ m : ℕ, frobPow b (m + 3) = frobPow b m := fun m => by
    rw [Nat.add_comm, ← frobPow_add_exp, hb8]
  have hpow2 : frobPow b 2 = b ^ 4 := frobPow_two _
  have hstep6 : ∀ n : ℕ,
      (∑ s ∈ (Finset.range (n + 6 + 2)).filter (fun s => s % 2 = 1), frobPow b (n + 6 + 1 - s)) =
        ∑ s ∈ (Finset.range (n + 2)).filter (fun s => s % 2 = 1), frobPow b (n + 1 - s) := by
    intro n
    have h6 : ∀ m : ℕ, frobPow b (m + 6) = frobPow b m := fun m => by
      rw [show m + 6 = m + 3 + 3 by omega, h3m, h3m]
    have hsplit : (Finset.range (n + 6 + 2)).filter (fun s => s % 2 = 1) =
        (Finset.range (n + 2)).filter (fun s => s % 2 = 1) ∪
          ((Finset.Ico (n + 2) (n + 8)).filter (fun s => s % 2 = 1)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hs1 hs2; omega)]
    have hfirst : (∑ s ∈ (Finset.range (n + 2)).filter (fun s => s % 2 = 1),
        frobPow b (n + 6 + 1 - s)) =
      ∑ s ∈ (Finset.range (n + 2)).filter (fun s => s % 2 = 1), frobPow b (n + 1 - s) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s < n + 2 := (Finset.mem_filter.mp hs).1 |> Finset.mem_range.mp
      rw [show n + 6 + 1 - s = (n + 1 - s) + 6 by omega, h6]
    have hsecond : (∑ s ∈ (Finset.Ico (n + 2) (n + 8)).filter (fun s => s % 2 = 1),
        frobPow b (n + 6 + 1 - s)) = 0 := by
      by_cases hn : n % 2 = 0
      · have hset : (Finset.Ico (n + 2) (n + 8)).filter (fun s => s % 2 = 1) =
            {n + 3, n + 5, n + 7} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
            Finset.mem_singleton]; omega
        rw [hset,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
          Finset.sum_singleton, show n + 6 + 1 - (n + 3) = 1 + 3 by omega,
          show n + 6 + 1 - (n + 5) = 2 by omega, show n + 6 + 1 - (n + 7) = 0 by omega,
          h3m, frobPow_one, hpow2, frobPow_zero]
        convert (show b + b ^ 2 + b ^ 4 = 0 from hb) using 1; abel
      · have hset : (Finset.Ico (n + 2) (n + 8)).filter (fun s => s % 2 = 1) =
            {n + 2, n + 4, n + 6} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
            Finset.mem_singleton]; omega
        rw [hset,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
          Finset.sum_singleton, show n + 6 + 1 - (n + 2) = 2 + 3 by omega,
          show n + 6 + 1 - (n + 4) = 3 by omega, show n + 6 + 1 - (n + 6) = 1 by omega,
          h3m, hb8, hpow2, frobPow_one]
        convert (show b + b ^ 2 + b ^ 4 = 0 from hb) using 1; abel
    rw [hfirst, hsecond, add_zero]
  by_cases h3 : 3 ∣ d
  · have hsum_all : ∀ q : ℕ,
        (∑ s ∈ (Finset.range (3 * q + 2)).filter (fun s => s % 2 = 1),
          frobPow b (3 * q + 1 - s)) + b ^ 4 = if Even (3 * q) then b ^ 2 else 0 := by
      intro q
      induction q using Nat.strong_induction_on with
      | h q ih =>
        match q with
        | 0 =>
          have hset : (Finset.range 2).filter (fun s => s % 2 = 1) = {1} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
          rw [if_pos ⟨0, rfl⟩, hset, Finset.sum_singleton, frobPow_zero]
          have h0 : b + b ^ 2 + b ^ 4 = 0 := hb
          calc b + b ^ 4 = (b + b ^ 2 + b ^ 4) + b ^ 2 := by
                rw [add_right_comm b (b ^ 2), add_assoc, gf2_add_self, add_zero]
            _ = b ^ 2 := by rw [h0, zero_add]
        | 1 =>
          have hset : (Finset.range 5).filter (fun s => s % 2 = 1) = {1, 3} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton]; omega
          have hnot : ¬ Even (3 * 1) := by rintro ⟨t, ht⟩; omega
          rw [if_neg hnot, hset, Finset.sum_insert (by simp), Finset.sum_singleton,
            show 3 * 1 + 1 - 1 = 3 by omega, show 3 * 1 + 1 - 3 = 1 by omega, hb8, frobPow_one]
          exact hb
        | q' + 2 =>
          rw [show 3 * (q' + 2) = 3 * q' + 6 by omega, hstep6, ih q' (by omega)]
          have : Even (3 * q' + 6) ↔ Even (3 * q') := by
            constructor <;> rintro ⟨t, ht⟩
            · exact ⟨t - 3, by omega⟩
            · exact ⟨t + 3, by omega⟩
          simp [this]
    rcases h3 with ⟨q, rfl⟩
    exact hsum_all q
  · have hsq := frobPow_eq_self_of_not_three_dvd (by omega) h3 hb8
    have h4 : b ^ 4 = b := by calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ = b := by rw [hsq, hsq]
    have h0 : b + b ^ 2 + b ^ 4 = 0 := hb
    rw [hsq, h4, gf2_add_self, zero_add] at h0
    subst h0
    simp [frobPow_map_zero]

private lemma sum_frobPow_d_add_2 {d : ℕ} (hd : 3 ≤ d) (u : GaloisField 2 d) :
    (∑ s ∈ Finset.range (d + 2), frobPow u (d + 1 - s)) = u ^ 4 + tailFrobSum d u := by
  have hd0 : d ≠ 0 := by omega
  have hpow2 : frobPow u 2 = u ^ 4 := frobPow_two u
  have hrev : (∑ s ∈ Finset.range (d + 2), frobPow u (d + 1 - s)) =
      ∑ r ∈ Finset.range (d + 2), frobPow u r :=
    Finset.sum_range_reflect (fun r => frobPow u r) (d + 2)
  rw [hrev, Finset.sum_range_succ, Finset.sum_range_succ,
    show d + 1 = d + 1 from rfl, frobPow_add_period hd0, frobPow_card hd0]
  have hsplit : Finset.range d = {0, 1, 2} ∪ Finset.Ico 3 d := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, frobPow_zero, frobPow_one, hpow2]
  change u + (u ^ 2 + u ^ 4) + tailFrobSum d u + u + u ^ 2 = u ^ 4 + tailFrobSum d u
  have h1 := gf2_add_self u
  have h2 := gf2_add_self (u ^ 2)
  calc u + (u ^ 2 + u ^ 4) + tailFrobSum d u + u + u ^ 2
      = (u + u) + (u ^ 2 + u ^ 2) + (u ^ 4 + tailFrobSum d u) := by abel
    _ = u ^ 4 + tailFrobSum d u := by rw [h1, h2, zero_add, zero_add]

private lemma sum_frobPow_d_add_3 {d : ℕ} (hd : 3 ≤ d) (u : GaloisField 2 d) :
    (∑ s ∈ Finset.range (d + 3), frobPow u (d + 2 - s)) = tailFrobSum d u := by
  have hd0 : d ≠ 0 := by omega
  have hpow2 : frobPow u 2 = u ^ 4 := frobPow_two u
  have hrev2 : (∑ s ∈ Finset.range (d + 2), frobPow u (d + 1 - s)) =
      ∑ r ∈ Finset.range (d + 2), frobPow u r :=
    Finset.sum_range_reflect (fun r => frobPow u r) (d + 2)
  have hrev : (∑ s ∈ Finset.range (d + 3), frobPow u (d + 2 - s)) =
      ∑ r ∈ Finset.range (d + 3), frobPow u r :=
    Finset.sum_range_reflect (fun r => frobPow u r) (d + 3)
  rw [hrev, Finset.sum_range_succ, show d + 1 + 1 = d + 2 by omega, frobPow_add_period hd0,
    ← hrev2, sum_frobPow_d_add_2 hd, hpow2]
  calc u ^ 4 + tailFrobSum d u + u ^ 4 = (u ^ 4 + u ^ 4) + tailFrobSum d u := by abel
    _ = tailFrobSum d u := by rw [gf2_add_self, zero_add]

private lemma frobTrace_split3 {d : ℕ} (hd : 3 ≤ d) (u : GaloisField 2 d) :
    u + u ^ 2 + (u ^ 4 + tailFrobSum d u) = frobTrace d u := by
  have hpow2 : frobPow u 2 = u ^ 4 := frobPow_two u
  have hsplit : Finset.range d = {0, 1, 2} ∪ Finset.Ico 3 d := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  rw [frobTrace, hsplit, Finset.sum_union (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, frobPow_zero, frobPow_one, hpow2]
  change u + u ^ 2 + (u ^ 4 + tailFrobSum d u) = u + (u ^ 2 + u ^ 4) + tailFrobSum d u
  abel

end GaloisField2

/-! ### Section 3: The Frobenius-Twisted Local Frobenius Family `A_d` (`FrobAlg d`) -/

section FrobAlgDef

/-- The finite-dimensional unital associative `𝔽₂`-algebra
`A_d = 𝔽_{2^d}⟨x, y⟩ / (u x - x u², u y - y u², y x - x y - y², x² - y^{d+2}, y^{d+3})`,
represented on its normal-form right `𝔽_{2^d}`-basis `{x^i y^j : i < 2, j < d + 3}` of total
`𝔽₂`-dimension `2 d (d + 3)`. -/
def FrobAlg (d : ℕ) : Type :=
  Fin 2 → Fin (d + 3) → GaloisField 2 d

namespace FrobAlg

noncomputable instance instAddCommGroup (d : ℕ) : AddCommGroup (FrobAlg d) :=
  Pi.addCommGroup

instance instFinite (d : ℕ) : Finite (FrobAlg d) :=
  Pi.finite

@[ext]
lemma ext {d : ℕ} {a b : FrobAlg d} (h : ∀ i j, a i j = b i j) : a = b :=
  funext fun i => funext fun j => h i j

@[simp]
private lemma zero_apply {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) :
    (0 : FrobAlg d) i j = 0 :=
  rfl

@[simp]
private lemma add_apply {d : ℕ} (a b : FrobAlg d) (i : Fin 2) (j : Fin (d + 3)) :
    (a + b) i j = a i j + b i j :=
  rfl

@[simp]
private lemma neg_apply {d : ℕ} (a : FrobAlg d) (i : Fin 2) (j : Fin (d + 3)) :
    (-a) i j = -a i j :=
  rfl

@[simp]
private lemma sub_apply {d : ℕ} (a b : FrobAlg d) (i : Fin 2) (j : Fin (d + 3)) :
    (a - b) i j = a i j - b i j :=
  rfl

@[simp]
private lemma sum_apply {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FrobAlg d)
    (i : Fin 2) (j : Fin (d + 3)) :
    (∑ t ∈ s, f t) i j = ∑ t ∈ s, f t i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [ha, ih]

private lemma add_self {d : ℕ} (a : FrobAlg d) : a + a = 0 := by
  ext i j; exact gf2_add_self (a i j)

private lemma neg_eq_self {d : ℕ} (a : FrobAlg d) : -a = a := by
  ext i j; exact gf2_neg (a i j)

private lemma sub_eq_add' {d : ℕ} (a b : FrobAlg d) : a - b = a + b := by
  ext i j; exact gf2_sub (a i j) (b i j)

/-- The basis element `x^i y^j u` of `FrobAlg d`. -/
noncomputable def single {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) (u : GaloisField 2 d) :
    FrobAlg d :=
  fun i' j' => if i' = i ∧ j' = j then u else 0

/-- Truncated basis element `x^i y^j u`, vanishing for `j ≥ d + 3`. -/
noncomputable def trunc {d : ℕ} (i : Fin 2) (j : ℕ) (u : GaloisField 2 d) : FrobAlg d :=
  if h : j < d + 3 then single i ⟨j, h⟩ u else 0

@[simp]
private lemma single_apply {d : ℕ} (i i' : Fin 2) (j j' : Fin (d + 3)) (u : GaloisField 2 d) :
    single i j u i' j' = if i' = i ∧ j' = j then u else 0 :=
  rfl

@[simp]
lemma single_zero {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) :
    single (d := d) i j 0 = 0 := by
  ext i' j'; simp [single]

lemma single_add {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) (u v : GaloisField 2 d) :
    single i j (u + v) = single i j u + single i j v := by
  ext i' j'; simp only [add_apply, single_apply]; split_ifs <;> simp

@[simp]
private lemma trunc_zero {d : ℕ} (i : Fin 2) (j : ℕ) : trunc (d := d) i j 0 = 0 := by
  simp [trunc]

private lemma trunc_add {d : ℕ} (i : Fin 2) (j : ℕ) (u v : GaloisField 2 d) :
    trunc i j (u + v) = trunc i j u + trunc i j v := by
  by_cases h : j < d + 3 <;> simp [trunc, h, single_add]

private lemma trunc_of_ge {d : ℕ} (i : Fin 2) {j : ℕ} (hj : d + 3 ≤ j) (u : GaloisField 2 d) :
    trunc i j u = 0 :=
  dif_neg (not_lt.mpr hj)

private lemma trunc_coe {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) (u : GaloisField 2 d) :
    trunc i j.1 u = single i j u :=
  dif_pos j.2

private lemma trunc_apply {d : ℕ} (i i' : Fin 2) (j : ℕ) (j' : Fin (d + 3))
    (u : GaloisField 2 d) :
    trunc i j u i' j' = if i' = i ∧ j'.1 = j then u else 0 := by
  by_cases h : j < d + 3
  · simp [trunc, h, Fin.ext_iff]
  · have hne : j'.1 ≠ j := by omega
    simp [trunc, h, hne]

private lemma decomp {d : ℕ} (a : FrobAlg d) :
    a = ∑ i : Fin 2, ∑ j : Fin (d + 3), single i j (a i j) := by
  ext i' j'
  simp only [sum_apply, single_apply]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; simp [Ne.symm hi]
  · simp

noncomputable def basisMul {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3))
    (u₁ : GaloisField 2 d) (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) : FrobAlg d :=
  if i₂ = 0 then
    trunc i₁ (j₁.1 + j₂.1) (frobPow u₁ j₂.1 * u₂)
  else
    let w := frobPow u₁ (1 + j₂.1) * u₂
    (if i₁ = 0 then trunc 1 (j₁.1 + j₂.1) w else trunc 0 (d + 2 + j₁.1 + j₂.1) w) +
      (if j₁.1 % 2 = 1 then trunc i₁ (j₁.1 + j₂.1 + 1) w else 0)

noncomputable def mulDef {d : ℕ} (a b : FrobAlg d) : FrobAlg d :=
  ∑ i₁ : Fin 2, ∑ j₁ : Fin (d + 3), ∑ i₂ : Fin 2, ∑ j₂ : Fin (d + 3),
    basisMul i₁ j₁ (a i₁ j₁) i₂ j₂ (b i₂ j₂)

private lemma basisMul_zero_left {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3)) (i₂ : Fin 2)
    (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) : basisMul i₁ j₁ 0 i₂ j₂ u₂ = 0 := by
  simp [basisMul, frobPow_map_zero]

private lemma basisMul_zero_right {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3))
    (u₁ : GaloisField 2 d) (i₂ : Fin 2) (j₂ : Fin (d + 3)) : basisMul i₁ j₁ u₁ i₂ j₂ 0 = 0 := by
  simp [basisMul]

private lemma basisMul_add_left {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3))
    (u₁ v₁ : GaloisField 2 d) (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) :
    basisMul i₁ j₁ (u₁ + v₁) i₂ j₂ u₂ =
      basisMul i₁ j₁ u₁ i₂ j₂ u₂ + basisMul i₁ j₁ v₁ i₂ j₂ u₂ := by
  by_cases hi₂ : i₂ = 0
  · simp [basisMul, hi₂, frobPow_map_add, add_mul, trunc_add]
  · simp only [basisMul, hi₂, ↓reduceIte, frobPow_map_add, add_mul]
    split_ifs <;> simp only [trunc_add, add_zero] <;> abel

private lemma basisMul_add_right {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3))
    (u₁ : GaloisField 2 d) (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ v₂ : GaloisField 2 d) :
    basisMul i₁ j₁ u₁ i₂ j₂ (u₂ + v₂) =
      basisMul i₁ j₁ u₁ i₂ j₂ u₂ + basisMul i₁ j₁ u₁ i₂ j₂ v₂ := by
  by_cases hi₂ : i₂ = 0
  · simp [basisMul, hi₂, mul_add, trunc_add]
  · simp only [basisMul, hi₂, ↓reduceIte, mul_add]
    split_ifs <;> simp only [trunc_add, add_zero] <;> abel

lemma mulDef_zero_left {d : ℕ} (a : FrobAlg d) : mulDef 0 a = 0 := by
  simp [mulDef, show ∀ i j, (0 : FrobAlg d) i j = 0 from fun _ _ => rfl, basisMul_zero_left]

lemma mulDef_zero_right {d : ℕ} (a : FrobAlg d) : mulDef a 0 = 0 := by
  simp [mulDef, show ∀ i j, (0 : FrobAlg d) i j = 0 from fun _ _ => rfl, basisMul_zero_right]

lemma mulDef_add_left {d : ℕ} (a b c : FrobAlg d) :
    mulDef (a + b) c = mulDef a c + mulDef b c := by
  simp only [mulDef, show ∀ i j, (a + b) i j = a i j + b i j from fun _ _ => rfl,
    basisMul_add_left, Finset.sum_add_distrib]

lemma mulDef_add_right {d : ℕ} (a b c : FrobAlg d) :
    mulDef a (b + c) = mulDef a b + mulDef a c := by
  simp only [mulDef, show ∀ i j, (b + c) i j = b i j + c i j from fun _ _ => rfl,
    basisMul_add_right, Finset.sum_add_distrib]

private lemma mulDef_single {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3)) (u₁ : GaloisField 2 d)
    (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) :
    mulDef (single i₁ j₁ u₁) (single i₂ j₂ u₂) = basisMul i₁ j₁ u₁ i₂ j₂ u₂ := by
  rw [mulDef, Finset.sum_eq_single i₁, Finset.sum_eq_single j₁, Finset.sum_eq_single i₂,
    Finset.sum_eq_single j₂]
  · simp [single]
  · intro j _ hj; simp [single, hj, basisMul_zero_right]
  · simp
  · intro i _ hi; simp [single, hi, basisMul_zero_right]
  · simp
  · intro j _ hj; simp [single, hj, basisMul_zero_left]
  · simp
  · intro i _ hi; simp [single, hi, basisMul_zero_left]
  · simp

private lemma mulDef_trunc_left {d : ℕ} (i₁ : Fin 2) (j₁ : ℕ) (u₁ : GaloisField 2 d)
    (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) :
    mulDef (trunc i₁ j₁ u₁) (single i₂ j₂ u₂) =
      if i₂ = 0 then
        trunc i₁ (j₁ + j₂.1) (frobPow u₁ j₂.1 * u₂)
      else
        let w := frobPow u₁ (1 + j₂.1) * u₂
        (if i₁ = 0 then trunc 1 (j₁ + j₂.1) w else trunc 0 (d + 2 + j₁ + j₂.1) w) +
          (if j₁ % 2 = 1 then trunc i₁ (j₁ + j₂.1 + 1) w else 0) := by
  by_cases hj₁ : j₁ < d + 3
  · simp [trunc, hj₁, mulDef_single, basisMul]
  · have hge : d + 3 ≤ j₁ := Nat.le_of_not_lt hj₁
    rw [trunc_of_ge i₁ hge, mulDef_zero_left]
    by_cases hi₂ : i₂ = 0
    · rw [if_pos hi₂, trunc_of_ge i₁ (by omega)]
    · rw [if_neg hi₂]
      dsimp only
      have h1 : (if i₁ = 0 then trunc 1 (j₁ + j₂.1) (frobPow u₁ (1 + j₂.1) * u₂)
          else trunc 0 (d + 2 + j₁ + j₂.1) (frobPow u₁ (1 + j₂.1) * u₂)) = 0 := by
        split_ifs
        · exact trunc_of_ge 1 (by omega : d + 3 ≤ j₁ + j₂.1) _
        · exact trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + j₁ + j₂.1) _
      have h2 : (if j₁ % 2 = 1 then trunc i₁ (j₁ + j₂.1 + 1) (frobPow u₁ (1 + j₂.1) * u₂)
          else 0) = 0 := by
        split_ifs
        · exact trunc_of_ge i₁ (by omega : d + 3 ≤ j₁ + j₂.1 + 1) _
        · rfl
      rw [h1, h2, add_zero]

private lemma mulDef_trunc_right {d : ℕ} (i₁ : Fin 2) (j₁ : Fin (d + 3)) (u₁ : GaloisField 2 d)
    (i₂ : Fin 2) (j₂ : ℕ) (u₂ : GaloisField 2 d) :
    mulDef (single i₁ j₁ u₁) (trunc i₂ j₂ u₂) =
      if i₂ = 0 then
        trunc i₁ (j₁.1 + j₂) (frobPow u₁ j₂ * u₂)
      else
        let w := frobPow u₁ (1 + j₂) * u₂
        (if i₁ = 0 then trunc 1 (j₁.1 + j₂) w else trunc 0 (d + 2 + j₁.1 + j₂) w) +
          (if j₁.1 % 2 = 1 then trunc i₁ (j₁.1 + j₂ + 1) w else 0) := by
  by_cases hj₂ : j₂ < d + 3
  · simp [trunc, hj₂, mulDef_single, basisMul]
  · have hge : d + 3 ≤ j₂ := Nat.le_of_not_lt hj₂
    rw [trunc_of_ge i₂ hge, mulDef_zero_right]
    by_cases hi₂ : i₂ = 0
    · rw [if_pos hi₂, trunc_of_ge i₁ (by omega)]
    · rw [if_neg hi₂]
      dsimp only
      have h1 : (if i₁ = 0 then trunc 1 (j₁.1 + j₂) (frobPow u₁ (1 + j₂) * u₂)
          else trunc 0 (d + 2 + j₁.1 + j₂) (frobPow u₁ (1 + j₂) * u₂)) = 0 := by
        split_ifs
        · exact trunc_of_ge 1 (by omega : d + 3 ≤ j₁.1 + j₂) _
        · exact trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + j₁.1 + j₂) _
      have h2 : (if j₁.1 % 2 = 1 then trunc i₁ (j₁.1 + j₂ + 1) (frobPow u₁ (1 + j₂) * u₂)
          else 0) = 0 := by
        split_ifs
        · exact trunc_of_ge i₁ (by omega : d + 3 ≤ j₁.1 + j₂ + 1) _
        · rfl
      rw [h1, h2, add_zero]

private lemma mulDef_sum_left {d : ℕ} {ι : Type} (s : Finset ι) (f : ι → FrobAlg d)
    (b : FrobAlg d) : mulDef (∑ x ∈ s, f x) b = ∑ x ∈ s, mulDef (f x) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulDef_zero_left]
  | insert x s hx ih => simp [hx, mulDef_add_left, ih]

private lemma mulDef_sum_right {d : ℕ} {ι : Type} (a : FrobAlg d) (s : Finset ι)
    (f : ι → FrobAlg d) : mulDef a (∑ x ∈ s, f x) = ∑ x ∈ s, mulDef a (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulDef_zero_right]
  | insert x s hx ih => simp [hx, mulDef_add_right, ih]

lemma mulDef_one_left {d : ℕ} (a : FrobAlg d) : mulDef (single 0 0 1) a = a := by
  conv_lhs => rw [decomp a]
  conv_rhs => rw [decomp a]
  rw [mulDef_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulDef_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulDef_single]
  fin_cases i <;> simp [basisMul, frobPow_map_one, trunc_coe]

lemma mulDef_one_right {d : ℕ} (a : FrobAlg d) : mulDef a (single 0 0 1) = a := by
  conv_lhs => rw [decomp a]
  conv_rhs => rw [decomp a]
  rw [mulDef_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulDef_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulDef_single]
  simp [basisMul, frobPow_zero, trunc_coe]

private lemma mulDef_single_assoc {d : ℕ} (hd0 : d ≠ 0)
    (i₁ : Fin 2) (j₁ : Fin (d + 3)) (u₁ : GaloisField 2 d)
    (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d)
    (i₃ : Fin 2) (j₃ : Fin (d + 3)) (u₃ : GaloisField 2 d) :
    mulDef (mulDef (single i₁ j₁ u₁) (single i₂ j₂ u₂)) (single i₃ j₃ u₃) =
      mulDef (single i₁ j₁ u₁) (mulDef (single i₂ j₂ u₂) (single i₃ j₃ u₃)) := by
  have hw : ∀ m n : ℕ,
      frobPow (frobPow u₁ m * u₂) n * u₃ = frobPow u₁ (m + n) * (frobPow u₂ n * u₃) :=
    fun m n => by rw [frobPow_map_mul, frobPow_add_exp, mul_assoc]
  fin_cases i₂ <;> fin_cases i₃
  · simp [mulDef_single, basisMul, mulDef_trunc_left, mulDef_trunc_right, add_assoc, hw]
  · simp only [mulDef_single, basisMul, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, mulDef_trunc_left, mulDef_add_right, mulDef_trunc_right, hw,
      show j₂.1 + (1 + j₃.1) = 1 + (j₂.1 + j₃.1) by omega, add_assoc]
    set W := frobPow u₁ (1 + (j₂.1 + j₃.1)) * (frobPow u₂ (1 + j₃.1) * u₃)
    set M := if i₁ = 0 then trunc 1 (j₁.1 + (j₂.1 + j₃.1)) W
      else trunc 0 (d + (2 + (j₁.1 + (j₂.1 + j₃.1)))) W
    by_cases h1 : j₁.1 % 2 = 1 <;> by_cases h2 : j₂.1 % 2 = 1
    · have h12 : (j₁.1 + j₂.1) % 2 ≠ 1 := by omega
      simp only [h1, h2, h12, ↓reduceIte, mulDef_trunc_right, Fin.isValue]
      rw [show j₂.1 + (j₃.1 + 1) = 1 + (j₂.1 + j₃.1) by omega,
        show frobPow u₁ (1 + (j₂.1 + j₃.1)) * (frobPow u₂ (1 + j₃.1) * u₃) = W from rfl,
        add_self, add_zero]
    · have h12 : (j₁.1 + j₂.1) % 2 = 1 := by omega
      simp only [h1, h2, h12, ↓reduceIte, mulDef_zero_right, add_zero]
    · have h12 : (j₁.1 + j₂.1) % 2 = 1 := by omega
      simp only [h1, h2, h12, ↓reduceIte, mulDef_trunc_right, Fin.isValue, zero_add]
      rw [show j₂.1 + (j₃.1 + 1) = 1 + (j₂.1 + j₃.1) by omega]
    · have h12 : (j₁.1 + j₂.1) % 2 ≠ 1 := by omega
      simp only [h1, h2, h12, ↓reduceIte, mulDef_zero_right, add_zero]
  · simp only [mulDef_single, basisMul, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      ↓reduceIte, mulDef_add_left]
    fin_cases i₁ <;> by_cases h1 : j₁.1 % 2 = 1 <;>
      simp only [h1, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero, add_zero,
        mulDef_zero_left, mulDef_trunc_left, mulDef_trunc_right, Fin.isValue, hw, add_assoc,
        show j₂.1 + (1 + j₃.1) = 1 + (j₂.1 + j₃.1) by omega,
        show j₂.1 + (j₃.1 + 1) = 1 + (j₂.1 + j₃.1) by omega]
  · have hexp : frobPow u₁ (d + 2 + j₂.1 + j₃.1) = frobPow u₁ (1 + j₂.1 + (1 + j₃.1)) := by
      rw [show d + 2 + j₂.1 + j₃.1 = d + (1 + j₂.1 + (1 + j₃.1)) by omega,
        frobPow_add_period hd0]
    fin_cases i₁
    · simp only [mulDef_single, basisMul, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
        ↓reduceIte, mulDef_add_left, mulDef_add_right]
      by_cases h1 : j₁.1 % 2 = 1 <;> by_cases h2 : j₂.1 % 2 = 1
      · have ha : (j₁.1 + j₂.1) % 2 ≠ 1 := by omega
        have hb : (j₁.1 + j₂.1 + 1) % 2 = 1 := by omega
        simp only [h1, h2, ↓reduceIte, mulDef_trunc_left, mulDef_trunc_right, Fin.isValue,
          one_ne_zero, ha, hb, add_zero, hw, hexp,
          show 1 + (j₂.1 + j₃.1 + 1) = 1 + j₂.1 + (1 + j₃.1) by omega,
          show j₁.1 + (d + 2 + j₂.1 + j₃.1) = d + 2 + (j₁.1 + j₂.1) + j₃.1 by omega,
          show j₁.1 + j₂.1 + 1 + j₃.1 = j₁.1 + (j₂.1 + j₃.1 + 1) by omega,
          show j₁.1 + (j₂.1 + j₃.1 + 1) + 1 = j₁.1 + j₂.1 + 1 + j₃.1 + 1 by omega]
      · have ha : (j₁.1 + j₂.1) % 2 = 1 := by omega
        have hb : (j₁.1 + j₂.1 + 1) % 2 ≠ 1 := by omega
        simp only [h1, h2, ↓reduceIte, mulDef_trunc_left, mulDef_trunc_right, mulDef_zero_right,
          Fin.isValue, one_ne_zero, ha, hb, add_zero, hw, hexp,
          show j₁.1 + (d + 2 + j₂.1 + j₃.1) = d + 2 + (j₁.1 + j₂.1) + j₃.1 by omega,
          show j₁.1 + j₂.1 + 1 + j₃.1 = j₁.1 + j₂.1 + j₃.1 + 1 by omega]
        rw [add_assoc, add_self, add_zero]
      · have ha : (j₁.1 + j₂.1) % 2 = 1 := by omega
        simp only [h1, h2, ↓reduceIte, mulDef_trunc_left, mulDef_trunc_right, mulDef_zero_left,
          Fin.isValue, one_ne_zero, ha, add_zero, hw, hexp,
          show 1 + (j₂.1 + j₃.1 + 1) = 1 + j₂.1 + (1 + j₃.1) by omega,
          show j₁.1 + (d + 2 + j₂.1 + j₃.1) = d + 2 + (j₁.1 + j₂.1) + j₃.1 by omega,
          show j₁.1 + (j₂.1 + j₃.1 + 1) = j₁.1 + j₂.1 + j₃.1 + 1 by omega]
      · have ha : (j₁.1 + j₂.1) % 2 ≠ 1 := by omega
        simp only [h1, h2, ↓reduceIte, mulDef_trunc_left, mulDef_trunc_right, mulDef_zero_left,
          mulDef_zero_right, Fin.isValue, one_ne_zero, ha, add_zero, hw, hexp,
          show j₁.1 + (d + 2 + j₂.1 + j₃.1) = d + 2 + (j₁.1 + j₂.1) + j₃.1 by omega]
    · simp only [mulDef_single, basisMul, Fin.isValue, Fin.mk_one, one_ne_zero,
        ↓reduceIte, mulDef_add_left, mulDef_add_right]
      by_cases h1 : j₁.1 % 2 = 1 <;> by_cases h2 : j₂.1 % 2 = 1 <;>
        simp only [h1, h2, ↓reduceIte, mulDef_trunc_left, mulDef_trunc_right, mulDef_zero_left,
          mulDef_zero_right, Fin.isValue, one_ne_zero, add_zero, hw, hexp,
          show 1 + (j₂.1 + j₃.1 + 1) = 1 + j₂.1 + (1 + j₃.1) by omega,
          show j₁.1 + (d + 2 + j₂.1 + j₃.1) = d + 2 + j₁.1 + j₂.1 + j₃.1 by omega,
          trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + j₁.1 + j₂.1 + j₃.1 + 1),
          trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + (j₁.1 + j₂.1 + 1) + j₃.1),
          trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + j₁.1 + (j₂.1 + j₃.1 + 1)),
          show j₁.1 + j₂.1 + 1 + j₃.1 + 1 = j₁.1 + (j₂.1 + j₃.1 + 1) + 1 by omega,
          ite_self, zero_add]
      · have hb : (j₁.1 + j₂.1 + 1) % 2 = 1 := by omega
        simp only [hb, ↓reduceIte]
      · have hb : (j₁.1 + j₂.1 + 1) % 2 ≠ 1 := by omega
        simp only [hb, ↓reduceIte, add_zero]

lemma mulDef_assoc {d : ℕ} [hd : NeZero d] (a b c : FrobAlg d) :
    mulDef (mulDef a b) c = mulDef a (mulDef b c) := by
  have hd0 : d ≠ 0 := hd.out
  have hbasis := fun i₁ j₁ u₁ i₂ j₂ u₂ i₃ j₃ u₃ =>
    mulDef_single_assoc (d := d) hd0 i₁ j₁ u₁ i₂ j₂ u₂ i₃ j₃ u₃
  have hsumL : ∀ {ι : Type} (s : Finset ι) (f : ι → FrobAlg d) (x y : FrobAlg d),
      (∀ i ∈ s, mulDef (mulDef (f i) x) y = mulDef (f i) (mulDef x y)) →
      mulDef (mulDef (∑ i ∈ s, f i) x) y = mulDef (∑ i ∈ s, f i) (mulDef x y) := by
    intro ι s f x y h
    induction s using Finset.cons_induction with
    | empty => simp [mulDef_zero_left]
    | cons i s hi ih =>
      rw [Finset.sum_cons, mulDef_add_left, mulDef_add_left, mulDef_add_left,
        h i (Finset.mem_cons_self i s), ih fun j hj => h j (Finset.mem_cons_of_mem hj)]
  have hsumM : ∀ {ι : Type} (s : Finset ι) (x : FrobAlg d) (f : ι → FrobAlg d) (y : FrobAlg d),
      (∀ i ∈ s, mulDef (mulDef x (f i)) y = mulDef x (mulDef (f i) y)) →
      mulDef (mulDef x (∑ i ∈ s, f i)) y = mulDef x (mulDef (∑ i ∈ s, f i) y) := by
    intro ι s x f y h
    induction s using Finset.cons_induction with
    | empty => simp [mulDef_zero_left, mulDef_zero_right]
    | cons i s hi ih =>
      rw [Finset.sum_cons, mulDef_add_right, mulDef_add_left, mulDef_add_left, mulDef_add_right,
        h i (Finset.mem_cons_self i s), ih fun j hj => h j (Finset.mem_cons_of_mem hj)]
  have hsumR : ∀ {ι : Type} (s : Finset ι) (x y : FrobAlg d) (f : ι → FrobAlg d),
      (∀ i ∈ s, mulDef (mulDef x y) (f i) = mulDef x (mulDef y (f i))) →
      mulDef (mulDef x y) (∑ i ∈ s, f i) = mulDef x (mulDef y (∑ i ∈ s, f i)) := by
    intro ι s x y f h
    induction s using Finset.cons_induction with
    | empty => simp [mulDef_zero_right]
    | cons i s hi ih =>
      rw [Finset.sum_cons, mulDef_add_right, mulDef_add_right, mulDef_add_right,
        h i (Finset.mem_cons_self i s), ih fun j hj => h j (Finset.mem_cons_of_mem hj)]
  rw [decomp a, decomp b, decomp c]
  refine hsumL _ _ _ _ fun i₁ _ => hsumL _ _ _ _ fun j₁ _ =>
    hsumM _ _ _ _ fun i₂ _ => hsumM _ _ _ _ fun j₂ _ =>
      hsumR _ _ _ _ fun i₃ _ => hsumR _ _ _ _ fun j₃ _ => hbasis i₁ j₁ _ i₂ j₂ _ i₃ j₃ _

private lemma zsmul_compat {d : ℕ} (n : ℤ) (a : FrobAlg d) : n • a = n • a :=
  rfl

private lemma nsmul_compat {d : ℕ} (n : ℕ) (a : FrobAlg d) : n • a = n • a :=
  rfl

lemma natCast_zero_single {d : ℕ} :
    single (d := d) 0 0 ((0 : ℕ) : GaloisField 2 d) = 0 := by
  rw [Nat.cast_zero, single_zero]

lemma natCast_succ_single {d : ℕ} (n : ℕ) :
    single (d := d) 0 0 ((n + 1 : ℕ) : GaloisField 2 d) =
      single 0 0 (n : GaloisField 2 d) + single 0 0 1 := by
  rw [Nat.cast_succ, single_add]

lemma intCast_negSucc_single {d : ℕ} (n : ℕ) :
    single (d := d) 0 0 (Int.negSucc n : GaloisField 2 d) =
      -single 0 0 ((n + 1 : ℕ) : GaloisField 2 d) := by
  rw [Int.cast_negSucc, neg_eq_self, gf2_neg]

noncomputable instance instRing (d : ℕ) [NeZero d] : Ring (FrobAlg d) where
  __ := instAddCommGroup d
  mul := mulDef
  one := single 0 0 1
  zero_mul := mulDef_zero_left
  mul_zero := mulDef_zero_right
  left_distrib := mulDef_add_right
  right_distrib := mulDef_add_left
  one_mul := mulDef_one_left
  mul_one := mulDef_one_right
  mul_assoc := mulDef_assoc
  natCast n := single 0 0 (n : GaloisField 2 d)
  natCast_zero := natCast_zero_single
  natCast_succ := natCast_succ_single
  intCast n := single 0 0 (n : GaloisField 2 d)
  intCast_ofNat n := congrArg (single 0 0) (Int.cast_natCast n)
  intCast_negSucc := intCast_negSucc_single

private lemma one_eq_single (d : ℕ) [NeZero d] : (1 : FrobAlg d) = single 0 0 1 :=
  rfl

private lemma mul_eq_mulDef {d : ℕ} [NeZero d] (a b : FrobAlg d) : a * b = mulDef a b :=
  rfl

lemma zmod2RingHom_map_mul (d : ℕ) [NeZero d] (c₁ c₂ : ZMod 2) :
    single (d := d) 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) (c₁ * c₂)) =
      single 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) c₁) *
        single 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) c₂) := by
  change single 0 0 _ = mulDef (single 0 0 _) (single 0 0 _)
  rw [map_mul, mulDef_single]
  simp only [basisMul, Fin.isValue, Fin.val_zero, ↓reduceIte, frobPow_zero, add_zero]
  change _ = if h : 0 < d + 3 then single 0 ⟨0, h⟩ _ else 0
  rw [dif_pos (by omega)]; rfl

/-- Canonical `𝔽₂`-algebra map `ZMod 2 →+* FrobAlg d`. -/
noncomputable def zmod2RingHom (d : ℕ) [NeZero d] : ZMod 2 →+* FrobAlg d where
  toFun c := single 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) c)
  map_one' := congrArg (single 0 0) (map_one (algebraMap (ZMod 2) (GaloisField 2 d)))
  map_mul' := zmod2RingHom_map_mul d
  map_zero' := (congrArg (single 0 0) (map_zero _)).trans (single_zero 0 0)
  map_add' c₁ c₂ := (congrArg (single 0 0) (map_add _ c₁ c₂)).trans (single_add 0 0 _ _)

lemma zmod2RingHom_commutes (d : ℕ) [NeZero d] (c : ZMod 2) (a : FrobAlg d) :
    zmod2RingHom d c * a = a * zmod2RingHom d c := by
  fin_cases c
  · change zmod2RingHom d 0 * a = a * zmod2RingHom d 0
    rw [map_zero, zero_mul, mul_zero]
  · change zmod2RingHom d 1 * a = a * zmod2RingHom d 1
    rw [map_one, one_mul, mul_one]

lemma zmod2RingHom_smul_def (d : ℕ) [NeZero d] (c : ZMod 2) (a : FrobAlg d) :
    (fun i j => c • a i j : FrobAlg d) = zmod2RingHom d c * a := by
  fin_cases c
  · change (fun i j => (0 : ZMod 2) • a i j : FrobAlg d) = zmod2RingHom d 0 * a
    rw [map_zero, zero_mul]; ext i j; simp
  · change (fun i j => (1 : ZMod 2) • a i j : FrobAlg d) = zmod2RingHom d 1 * a
    rw [map_one, one_mul]; ext i j; simp

noncomputable instance instAlgebraZMod2 (d : ℕ) [NeZero d] : Algebra (ZMod 2) (FrobAlg d) where
  smul c a i j := c • a i j
  algebraMap := zmod2RingHom d
  commutes' := zmod2RingHom_commutes d
  smul_def' := zmod2RingHom_smul_def d

instance instFiniteDimensional (d : ℕ) [NeZero d] : FiniteDimensional (ZMod 2) (FrobAlg d) :=
  Module.Finite.of_finite

instance instNontrivial (d : ℕ) [NeZero d] : Nontrivial (FrobAlg d) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrFun (congrFun h 0) 0)⟩⟩

/-- Embedding of the separable residue field `𝔽_{2^d}` into `FrobAlg d`. -/
noncomputable def constL {d : ℕ} (u : GaloisField 2 d) : FrobAlg d :=
  single 0 0 u

/-- The first radical generator `x` of `FrobAlg d`. -/
noncomputable def genX (d : ℕ) : FrobAlg d :=
  single 1 0 1

/-- The second radical generator `y` of `FrobAlg d`. -/
noncomputable def genY (d : ℕ) : FrobAlg d :=
  single 0 1 1

private lemma single_mul {d : ℕ} [NeZero d] (i₁ : Fin 2) (j₁ : Fin (d + 3))
    (u₁ : GaloisField 2 d) (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) :
    single i₁ j₁ u₁ * single i₂ j₂ u₂ = basisMul i₁ j₁ u₁ i₂ j₂ u₂ :=
  mulDef_single i₁ j₁ u₁ i₂ j₂ u₂

private lemma constL_add {d : ℕ} (u v : GaloisField 2 d) :
    constL (u + v) = constL u + constL v :=
  single_add 0 0 u v

private lemma constL_mul {d : ℕ} [NeZero d] (u v : GaloisField 2 d) :
    constL u * constL v = constL (u * v) := by
  rw [constL, constL, single_mul]
  simp [basisMul, frobPow_zero, constL, trunc]

@[simp]
private lemma constL_one (d : ℕ) [NeZero d] : constL (1 : GaloisField 2 d) = 1 :=
  rfl

@[simp]
private lemma constL_zero (d : ℕ) : constL (0 : GaloisField 2 d) = 0 :=
  single_zero 0 0

private lemma constL_mul_single {d : ℕ} [NeZero d] (u : GaloisField 2 d) (i : Fin 2)
    (j : Fin (d + 3)) (v : GaloisField 2 d) :
    constL u * single i j v = single i j (frobPow u (i.1 + j.1) * v) := by
  rw [constL, single_mul]
  fin_cases i <;> simp [basisMul, trunc_coe]

private lemma single_mul_constL {d : ℕ} [NeZero d] (i : Fin 2) (j : Fin (d + 3))
    (v u : GaloisField 2 d) :
    single i j v * constL u = single i j (v * u) := by
  simp [constL, single_mul, basisMul, frobPow_zero, trunc_coe]

private lemma genY_pow {d : ℕ} [NeZero d] (k : ℕ) : genY d ^ k = trunc 0 k 1 := by
  induction k with
  | zero => rw [pow_zero, one_eq_single]; exact (trunc_coe 0 0 1).symm
  | succ m ih =>
    rw [pow_succ, ih, genY, mul_eq_mulDef, mulDef_trunc_left]
    simp [frobPow_map_one]

/-- The defining relations of `FrobAlg d`: `u x = x u²`, `u y = y u²`, `y x = x y + y²`,
`x² = y^{d+2}`, and `y^{d+3} = 0`. -/
theorem defining_relations (d : ℕ) [NeZero d] :
    (∀ u : GaloisField 2 d, constL u * genX d = genX d * constL (u ^ 2)) ∧
    (∀ u : GaloisField 2 d, constL u * genY d = genY d * constL (u ^ 2)) ∧
    genY d * genX d = genX d * genY d + genY d ^ 2 ∧
    genX d ^ 2 = genY d ^ (d + 2) ∧
    genY d ^ (d + 3) = 0 := by
  refine ⟨fun u => ?_, fun u => ?_, ?_, ?_, ?_⟩
  · simp [genX, constL_mul_single, single_mul_constL, frobPow_one]
  · simp [genY, constL_mul_single, single_mul_constL, frobPow_one]
  · rw [genY_pow 2, genX, genY, single_mul, single_mul]
    simp [basisMul, frobPow_map_one]
  · rw [sq, genY_pow (d + 2), genX, single_mul]
    simp [basisMul, frobPow_map_one]
  · rw [genY_pow (d + 3), trunc_of_ge 0 (le_refl _)]

private lemma single_eq_gen {d : ℕ} [NeZero d] (i : Fin 2) (j : Fin (d + 3))
    (u : GaloisField 2 d) :
    single i j u = (if i = 0 then 1 else genX d) * genY d ^ j.1 * constL u := by
  rw [genY_pow, trunc_coe]
  fin_cases i
  · simp [single_mul_constL]
  · simp [genX, single_mul, basisMul, frobPow_map_one, trunc_coe, single_mul_constL]

/-- Exact `𝔽₂`-dimension of `FrobAlg d`: `dim_{𝔽₂} A_d = 2 d (d + 3)`. -/
theorem finrank_frobAlg (d : ℕ) [hd : NeZero d] :
    Module.finrank (ZMod 2) (FrobAlg d) = 2 * d * (d + 3) := by
  change Module.finrank (ZMod 2) (Fin 2 → Fin (d + 3) → GaloisField 2 d) = 2 * d * (d + 3)
  simp only [Module.finrank_pi_fintype, GaloisField.finrank 2 hd.out, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma mul_zero_zero {d : ℕ} [NeZero d] (a b : FrobAlg d) :
    (a * b) 0 0 = a 0 0 * b 0 0 := by
  rw [mul_eq_mulDef, mulDef]
  simp only [sum_apply]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0, Finset.sum_eq_single 0,
    Finset.sum_eq_single 0]
  · simp [basisMul, frobPow_zero, trunc_apply]
  · intro j₂ _ hj₂
    have : 0 ≠ j₂.1 := fun h => hj₂ (Fin.ext h.symm)
    simp [basisMul, trunc_apply, this]
  · simp
  · intro i₂ _ hi₂
    have hi : i₂ = 1 := by fin_cases i₂ <;> simp_all
    subst hi
    simp only [basisMul, Fin.isValue, one_ne_zero, ↓reduceIte, add_apply, trunc_apply]
    by_cases hp : (0 : ℕ) % 2 = 1 <;> simp [hp, trunc_apply]
  · simp
  · intro j₁ _ hj₁
    have hne : j₁.1 ≠ 0 := fun h => hj₁ (Fin.ext h)
    refine Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun j₂ _ => ?_
    fin_cases i₂
    · simp [basisMul, trunc_apply, show 0 ≠ j₁.1 + j₂.1 by omega]
    · simp only [basisMul, Fin.isValue, ↓reduceIte]
      by_cases hp : j₁.1 % 2 = 1 <;> simp [hp, trunc_apply]
  · simp
  · intro i₁ _ hi₁
    have hi : i₁ = 1 := by fin_cases i₁ <;> simp_all
    subst hi
    refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun i₂ _ =>
      Finset.sum_eq_zero fun j₂ _ => ?_
    fin_cases i₂
    · simp [basisMul, trunc_apply]
    · simp only [basisMul, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, add_apply,
        trunc_apply, true_and, Fin.val_zero]
      rw [if_neg (by omega : (0 : ℕ) ≠ d + 2 + j₁.1 + j₂.1), zero_add]
      by_cases hp : j₁.1 % 2 = 1 <;> simp [hp, trunc_apply]
  · simp

private def radWeight {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) : ℕ :=
  if i = 0 then j.1 else j.1 + 1

private lemma basisMul_eq_zero_of_radWeight {d : ℕ} {k : ℕ}
    (i₁ : Fin 2) (j₁ : Fin (d + 3)) (u₁ : GaloisField 2 d)
    (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d)
    (i : Fin 2) (j : Fin (d + 3))
    (h1 : k ≤ radWeight i₁ j₁) (h2 : 1 ≤ radWeight i₂ j₂) (hij : radWeight i j < k + 1) :
    basisMul i₁ j₁ u₁ i₂ j₂ u₂ i j = 0 := by
  have hj : j.1 < d + 3 := j.2
  have hcheck : ∀ m : ℕ, j.1 ≠ m → ∀ v : GaloisField 2 d, (if j.1 = m then v else 0) = 0 :=
    fun m hm _ => if_neg hm
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i <;>
    simp only [radWeight, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      one_ne_zero] at h1 h2 hij
  · simp [basisMul, trunc_apply, hcheck (j₁.1 + j₂.1) (by omega)]
  · simp [basisMul, trunc_apply]
  · simp only [basisMul, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      add_apply, trunc_apply]
    by_cases hp : j₁.1 % 2 = 1 <;> simp [hp, trunc_apply, hcheck (j₁.1 + j₂.1 + 1) (by omega)]
  · simp only [basisMul, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      add_apply, trunc_apply, true_and, hcheck (j₁.1 + j₂.1) (by omega), zero_add]
    by_cases hp : j₁.1 % 2 = 1 <;> simp [hp, trunc_apply]
  · simp [basisMul, trunc_apply]
  · simp [basisMul, trunc_apply, hcheck (j₁.1 + j₂.1) (by omega)]
  · simp only [basisMul, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      add_apply, trunc_apply, true_and, hcheck (d + 2 + j₁.1 + j₂.1) (by omega), zero_add]
    by_cases hp : j₁.1 % 2 = 1 <;> simp [hp, trunc_apply]
  · simp only [basisMul, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte,
      add_apply, trunc_apply, false_and, zero_add]
    by_cases hp : j₁.1 % 2 = 1 <;> simp [hp, trunc_apply, hcheck (j₁.1 + j₂.1 + 1) (by omega)]

private lemma nilpotent_of_zero_zero {d : ℕ} [NeZero d] {a : FrobAlg d} (ha : a 0 0 = 0) :
    a ^ (d + 4) = 0 := by
  have hstep : ∀ (k : ℕ) (b : FrobAlg d),
      (∀ i j, radWeight i j < k → b i j = 0) →
      ∀ i j, radWeight i j < k + 1 → (b * a) i j = 0 := by
    intro k b hb i j hij
    rw [mul_eq_mulDef, mulDef]
    simp only [sum_apply]
    refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun j₁ _ =>
      Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun j₂ _ => ?_
    by_cases h1 : radWeight i₁ j₁ < k
    · rw [hb i₁ j₁ h1, basisMul_zero_left]; rfl
    · by_cases h2 : radWeight i₂ j₂ < 1
      · have hi₂ : i₂ = 0 := by fin_cases i₂ <;> simp_all [radWeight]
        have hj₂ : j₂ = 0 := by
          subst hi₂; simp only [radWeight, ↓reduceIte] at h2
          exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h2))
        subst hi₂ hj₂
        rw [ha, basisMul_zero_right]; rfl
      · exact basisMul_eq_zero_of_radWeight i₁ j₁ _ i₂ j₂ _ i j
          (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2) hij
  have hpow : ∀ k : ℕ, ∀ i j, radWeight i j < k → (a ^ (k)) i j = 0 := by
    intro k
    induction k with
    | zero => intro i j h; omega
    | succ m ih =>
      intro i j hij
      rw [pow_succ]
      exact hstep m (a ^ m) ih i j hij
  ext i j
  refine hpow (d + 4) i j ?_
  fin_cases i
  · simp [radWeight]; omega
  · simp [radWeight]

private lemma isUnit_iff_zero_zero {d : ℕ} [NeZero d] (a : FrobAlg d) :
    IsUnit a ↔ a 0 0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : ((u : FrobAlg d) * ↑u⁻¹) 0 0 = 0 := by rw [mul_zero_zero, h0, zero_mul]
    rw [Units.mul_inv] at h1
    exact one_ne_zero h1
  · intro hne
    let b : FrobAlg d := a * constL (a 0 0)⁻¹
    have hb0 : (1 - b) 0 0 = 0 := by
      simp only [sub_apply, one_eq_single, single_apply, and_self, ↓reduceIte, b, mul_zero_zero,
        constL, mul_inv_cancel₀ hne, sub_self]
    have hnil : IsNilpotent (1 - b) := ⟨d + 4, nilpotent_of_zero_zero hb0⟩
    have hbu : IsUnit b := by
      have := hnil.isUnit_one_sub
      simpa using this
    have hcu : IsUnit (constL (a 0 0)) :=
      ⟨⟨constL (a 0 0), constL (a 0 0)⁻¹,
        by rw [constL_mul, mul_inv_cancel₀ hne, constL_one],
        by rw [constL_mul, inv_mul_cancel₀ hne, constL_one]⟩, rfl⟩
    have hab : b * constL (a 0 0) = a := by
      simp [b, mul_assoc, constL_mul, inv_mul_cancel₀ hne]
    exact hab ▸ hbu.mul hcu

private lemma isLocalRing_proof (d : ℕ) [NeZero d] : IsLocalRing (FrobAlg d) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, isUnit_iff_zero_zero, not_not] at ha hb ⊢
    change a 0 0 + b 0 0 = 0
    rw [ha, hb, add_zero]

instance instIsLocalRing (d : ℕ) [NeZero d] : IsLocalRing (FrobAlg d) :=
  isLocalRing_proof d

/-- `FrobAlg d` is never semisimple (its radical generator `y` is nonzero and nilpotent). -/
theorem not_isSemisimpleRing_frobAlg (d : ℕ) [NeZero d] : ¬ IsSemisimpleRing (FrobAlg d) := by
  refine not_isSemisimpleRing_of_isLocal_of_nilpotent (y := genY d) ?_ ?_
  · intro h
    have := congrArg (fun a : FrobAlg d => a 0 1) h
    exact one_ne_zero this
  · rw [isUnit_iff_zero_zero]
    simp [genY, single]

/-- Characterization of the Jacobson radical (nonunits) `J(FrobAlg d) = {a : a 0 0 = 0}` and its
exact nilpotency index `d + 4` (`J^{d+4} = 0` while `J^{d+3} ≠ 0`). -/
theorem jacobsonRadical_nilpotency_frobAlg (d : ℕ) [NeZero d] :
    (∀ a : FrobAlg d, ¬ IsUnit a ↔ a 0 0 = 0) ∧
    (∀ f : Fin (d + 4) → FrobAlg d, (∀ t, ¬ IsUnit (f t)) → (List.ofFn f).prod = 0) ∧
    (∃ f : Fin (d + 3) → FrobAlg d, (∀ t, ¬ IsUnit (f t)) ∧ (List.ofFn f).prod ≠ 0) := by
  have hmem : ∀ a : FrobAlg d, ¬ IsUnit a ↔ a 0 0 = 0 := fun a => by
    rw [isUnit_iff_zero_zero, not_not]
  have hprod_le : ∀ (L : List (FrobAlg d)), (∀ a ∈ L, a 0 0 = 0) →
      ∀ i j, radWeight i j < L.length → L.prod i j = 0 := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ i j h; simp at h
    | append_singleton M a ih =>
      intro hL i j hij
      have hM : ∀ x ∈ M, x 0 0 = 0 := fun x hx => hL x (List.mem_append_left _ hx)
      have ha : a 0 0 = 0 := hL a (List.mem_append_right _ (List.mem_singleton_self a))
      rw [List.length_append, List.length_singleton] at hij
      rw [List.prod_append, List.prod_singleton, mul_eq_mulDef, mulDef]
      simp only [sum_apply]
      refine Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun j₁ _ =>
        Finset.sum_eq_zero fun i₂ _ => Finset.sum_eq_zero fun j₂ _ => ?_
      by_cases h1 : radWeight i₁ j₁ < M.length
      · rw [ih hM i₁ j₁ h1, basisMul_zero_left]; rfl
      · by_cases h2 : radWeight i₂ j₂ < 1
        · have hi₂ : i₂ = 0 := by fin_cases i₂ <;> simp_all [radWeight]
          have hj₂ : j₂ = 0 := by
            subst hi₂; simp only [radWeight, ↓reduceIte] at h2
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h2))
          subst hi₂ hj₂; rw [ha, basisMul_zero_right]; rfl
        · exact basisMul_eq_zero_of_radWeight i₁ j₁ _ i₂ j₂ _ i j
            (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2) hij
  refine ⟨hmem, fun f hf => ?_, ?_⟩
  · ext i j
    refine hprod_le (List.ofFn f) ?_ i j ?_
    · intro a ha
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
      exact (hmem _).mp (hf t)
    · rw [List.length_ofFn]
      fin_cases i
      · simp [radWeight]; omega
      · simp [radWeight]
  · refine ⟨fun t => if t.1 = 0 then genX d else genY d, fun t => ?_, fun h0 => ?_⟩
    · rw [hmem]; by_cases ht : t.1 = 0 <;> simp [ht, genX, genY]
    · have hlist : (List.ofFn fun t : Fin (d + 3) => if t.1 = 0 then genX d else genY d).prod =
          genX d * genY d ^ (d + 2) := by
        rw [List.ofFn_succ, List.prod_cons]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
        congr 1
        rw [List.ofFn_const, List.prod_replicate]
      rw [hlist] at h0
      have hval : (genX d * genY d ^ (d + 2)) 1 ⟨d + 2, by omega⟩ = 1 := by
        rw [genY_pow, show trunc (d := d) 0 (d + 2) 1 = single 0 ⟨d + 2, by omega⟩ 1 from
          dif_pos (by omega), genX, single_mul]
        simp [basisMul, frobPow_map_one, trunc_apply]
      rw [h0] at hval
      exact one_ne_zero hval.symm

lemma frobeniusForm_add (d : ℕ) [NeZero d] (a b : FrobAlg d) :
    frobTraceZMod d ((a + b) 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) =
      frobTraceZMod d (a 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) +
      frobTraceZMod d (b 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) :=
  map_add (frobTraceZMod d) _ _

lemma frobeniusForm_smul (d : ℕ) [NeZero d] (c : ZMod 2) (a : FrobAlg d) :
    frobTraceZMod d ((c • a) 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) =
      c • frobTraceZMod d (a 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) :=
  map_smul (frobTraceZMod d) c _

/-- The Frobenius `𝔽₂`-linear functional `λ_d(a) = Tr_{𝔽_{2^d}/𝔽₂}(a_{1, d+2})` on `FrobAlg d`. -/
noncomputable def frobeniusForm (d : ℕ) [NeZero d] : FrobAlg d →ₗ[ZMod 2] ZMod 2 where
  toFun a := frobTraceZMod d (a 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩)
  map_add' := frobeniusForm_add d
  map_smul' := frobeniusForm_smul d

noncomputable def nakayamaFun {d : ℕ} (a : FrobAlg d) : FrobAlg d :=
  fun i j => frobPow (a i j) 3

lemma nakayama_zero (d : ℕ) : nakayamaFun (0 : FrobAlg d) = 0 := by
  ext i j; exact frobPow_map_zero 3

lemma nakayama_add (d : ℕ) (a b : FrobAlg d) :
    nakayamaFun (a + b) = nakayamaFun a + nakayamaFun b := by
  ext i j; exact frobPow_map_add (a i j) (b i j) 3

lemma nakayama_mul (d : ℕ) [NeZero d] (a b : FrobAlg d) :
    nakayamaFun (a * b) = nakayamaFun a * nakayamaFun b := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → FrobAlg d),
      nakayamaFun (∑ t ∈ s, f t) = ∑ t ∈ s, nakayamaFun (f t) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => exact nakayama_zero d
    | insert t s hts ih => simp only [Finset.sum_insert hts, nakayama_add, ih]
  have htr : ∀ i j u, nakayamaFun (trunc (d := d) i j u) = trunc i j (frobPow u 3) := by
    intro i j u; ext i' j'
    change frobPow (trunc i j u i' j') 3 = trunc i j (frobPow u 3) i' j'
    simp only [trunc_apply]
    split_ifs <;> simp [frobPow_map_zero]
  rw [mul_eq_mulDef, mul_eq_mulDef, mulDef, mulDef]
  simp only [hsum]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  have hfcomm : ∀ (u : GaloisField 2 d) m,
      frobPow (frobPow u m) 3 = frobPow (frobPow u 3) m := fun u m => by
    rw [frobPow_add_exp, frobPow_add_exp, add_comm]
  change nakayamaFun (basisMul i₁ j₁ (a i₁ j₁) i₂ j₂ (b i₂ j₂)) =
    basisMul i₁ j₁ (frobPow (a i₁ j₁) 3) i₂ j₂ (frobPow (b i₂ j₂) 3)
  fin_cases i₂
  · simp [basisMul, htr, frobPow_map_mul, hfcomm]
  · simp only [basisMul, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, nakayama_add]
    congr 1
    · split_ifs <;> simp [htr, frobPow_map_mul, hfcomm]
    · split_ifs <;> simp [htr, frobPow_map_mul, hfcomm, nakayama_zero]

lemma nakayama_one (d : ℕ) [NeZero d] : nakayamaFun (1 : FrobAlg d) = 1 := by
  ext i j
  change frobPow (single 0 0 1 i j) 3 = single 0 0 1 i j
  simp only [single_apply]
  split_ifs
  · exact frobPow_map_one 3
  · exact frobPow_map_zero 3

lemma nakayama_commutes (d : ℕ) [NeZero d] (c : ZMod 2) :
    nakayamaFun (algebraMap (ZMod 2) (FrobAlg d) c) = algebraMap (ZMod 2) (FrobAlg d) c := by
  rw [Algebra.algebraMap_eq_smul_one, zmod2_smul_eq]
  split_ifs
  · exact nakayama_zero d
  · exact nakayama_one d

lemma nakayama_bijective (d : ℕ) : Function.Bijective (nakayamaFun (d := d)) := by
  refine Finite.injective_iff_bijective.mp fun a b hab => ?_
  ext i j
  exact frobPow_injective 3 (congrFun (congrFun hab i) j)

/-- The Nakayama `𝔽₂`-algebra automorphism `ν_d(x^i y^j u) = x^i y^j u⁸` of `FrobAlg d`. -/
noncomputable def nakayamaAut (d : ℕ) [NeZero d] : FrobAlg d ≃ₐ[ZMod 2] FrobAlg d :=
  AlgEquiv.ofBijective
    { toFun := nakayamaFun
      map_one' := nakayama_one d
      map_mul' := nakayama_mul d
      map_zero' := nakayama_zero d
      map_add' := nakayama_add d
      commutes' := nakayama_commutes d }
    (nakayama_bijective d)

/-- Nondegeneracy of `frobeniusForm d` for all `d ≥ 1`, and the explicit Nakayama identity
`λ_d(a b) = λ_d(b ν_d(a))` for all odd `d ≥ 1`. -/
theorem frobeniusForm_nondegenerate (d : ℕ) [hd : NeZero d] :
    ∀ b : FrobAlg d, (∀ a : FrobAlg d, frobeniusForm d (a * b) = 0) → b = 0 := by
  have hd0 : d ≠ 0 := hd.out
  let top : Fin (d + 3) := ⟨d + 2, Nat.lt_succ_self (d + 2)⟩
  have hpair_zero : ∀ {v : GaloisField 2 d} (m : ℕ),
      (∀ u : GaloisField 2 d, frobTraceZMod d (frobPow u m * v) = 0) → v = 0 := by
    intro v m hv
    by_contra hne
    obtain ⟨θ, hθ⟩ := frobTrace_surjective hd0
    obtain ⟨u, hu⟩ := frobPow_surjective hd0 m (θ * v⁻¹)
    have hu' : frobPow u m = θ * v⁻¹ := hu
    have h0 := (frobTraceZMod_eq_zero_iff _).mp (hv u)
    rw [hu', mul_assoc, inv_mul_cancel₀ hne, mul_one, hθ] at h0
    exact one_ne_zero h0
  intro b hb
  have hb1 : ∀ k : Fin (d + 3), b 1 k = 0 := by
    intro k
    let j : Fin (d + 3) := ⟨d + 2 - k.1, by omega⟩
    refine hpair_zero (1 + k.1) fun u => ?_
    have h := hb (single 0 j u)
    have hcoeff : (single 0 j u * b) 1 top = frobPow u (1 + k.1) * b 1 k := by
      conv_lhs => rw [decomp b]
      rw [mul_eq_mulDef, mulDef_sum_right, Fin.sum_univ_two, mulDef_sum_right, mulDef_sum_right]
      simp only [add_apply, sum_apply, mulDef_single]
      have h0 : (∑ x : Fin (d + 3), basisMul 0 j u 0 x (b 0 x) 1 top) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [basisMul, trunc_apply]
      rw [h0, zero_add]
      rw [Finset.sum_eq_single k]
      · have hjk : top.1 = j.1 + k.1 := by dsimp [top, j]; omega
        simp only [basisMul, Fin.isValue, one_ne_zero, ↓reduceIte, add_apply, trunc_apply,
          true_and, hjk]
        by_cases hp : j.1 % 2 = 1 <;> simp [hp, trunc_apply]
      · intro x _ hx
        have hne : top.1 ≠ j.1 + x.1 := fun he => hx (Fin.ext (by dsimp [top, j] at he; omega))
        simp only [basisMul, Fin.isValue, one_ne_zero, ↓reduceIte, add_apply, trunc_apply,
          true_and, hne]
        by_cases hp : j.1 % 2 = 1 <;> simp [hp, trunc_apply]
      · simp
    simpa [frobeniusForm, top, hcoeff] using h
  have hb0 : ∀ k : Fin (d + 3), b 0 k = 0 := by
    intro k
    let j : Fin (d + 3) := ⟨d + 2 - k.1, by omega⟩
    refine hpair_zero k.1 fun u => ?_
    have h := hb (single 1 j u)
    have hcoeff : (single 1 j u * b) 1 top = frobPow u k.1 * b 0 k := by
      conv_lhs => rw [decomp b]
      rw [mul_eq_mulDef, mulDef_sum_right, Fin.sum_univ_two, mulDef_sum_right, mulDef_sum_right]
      simp only [add_apply, sum_apply, mulDef_single, hb1, basisMul_zero_right, zero_apply,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · have hjk : top.1 = j.1 + k.1 := by dsimp [top, j]; omega
        simp [basisMul, trunc_apply, hjk]
      · intro x _ hx
        have hne : top.1 ≠ j.1 + x.1 := fun he => hx (Fin.ext (by dsimp [top, j] at he; omega))
        simp [basisMul, trunc_apply, hne]
      · simp
    simpa [frobeniusForm, top, hcoeff] using h
  ext i k
  fin_cases i
  · exact hb0 k
  · exact hb1 k

private lemma frobeniusForm_nakayama_single {d : ℕ} [hd : NeZero d] (hodd : Odd d)
    (i₁ : Fin 2) (j₁ : Fin (d + 3)) (u₁ : GaloisField 2 d)
    (i₂ : Fin 2) (j₂ : Fin (d + 3)) (u₂ : GaloisField 2 d) :
    frobeniusForm d (single i₁ j₁ u₁ * single i₂ j₂ u₂) =
      frobeniusForm d (single i₂ j₂ u₂ * single i₁ j₁ (frobPow u₁ 3)) := by
  have hd0 : d ≠ 0 := hd.out
  have htr_frob : ∀ (z : GaloisField 2 d) (m : ℕ),
      frobTraceZMod d (frobPow z m) = frobTraceZMod d z := by
    intro z m
    have hstep : ∀ w : GaloisField 2 d, frobTrace d (w ^ 2) = frobTrace d w := fun w => by
      have := frobTrace_add_sq hd0 w
      rw [frobTrace_add] at this
      calc frobTrace d (w ^ 2) = frobTrace d w + (frobTrace d w + frobTrace d (w ^ 2)) := by
            rw [← add_assoc, gf2_add_self, zero_add]
        _ = frobTrace d w := by rw [this, add_zero]
    have hm : frobTrace d (frobPow z m) = frobTrace d z := by
      induction m with
      | zero => simp [frobPow_zero]
      | succ k ih => rw [frobPow_succ, hstep, ih]
    classical
    simp [frobTraceZMod, hm]
  let top : Fin (d + 3) := ⟨d + 2, Nat.lt_succ_self (d + 2)⟩
  change frobTraceZMod d ((single i₁ j₁ u₁ * single i₂ j₂ u₂) 1 top) =
    frobTraceZMod d ((single i₂ j₂ u₂ * single i₁ j₁ (frobPow u₁ 3)) 1 top)
  simp only [single_mul]
  fin_cases i₁ <;> fin_cases i₂
  · simp [basisMul, trunc_apply]
  · simp only [basisMul, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      add_apply, trunc_apply, true_and]
    have h0 : (if j₁.1 % 2 = 1 then trunc (d := d) 0 (j₁.1 + j₂.1 + 1)
        (frobPow u₁ (1 + j₂.1) * u₂) else 0) 1 top = 0 := by
      split_ifs <;> simp [trunc_apply]
    rw [h0, add_zero]
    by_cases hsum : top.1 = j₁.1 + j₂.1
    · have hsum2 : top.1 = j₂.1 + j₁.1 := by omega
      rw [if_pos hsum, if_pos hsum2, ← htr_frob (frobPow u₁ (1 + j₂.1) * u₂) j₁.1,
        frobPow_map_mul, frobPow_add_exp,
        show 1 + j₂.1 + j₁.1 = d + 3 by dsimp [top] at hsum; omega,
        frobPow_add_period hd0, mul_comm]
    · have hsum2 : top.1 ≠ j₂.1 + j₁.1 := by omega
      rw [if_neg hsum, if_neg hsum2]
  · simp only [basisMul, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      add_apply, trunc_apply, true_and]
    have h0 : (if j₂.1 % 2 = 1 then trunc (d := d) 0 (j₂.1 + j₁.1 + 1)
        (frobPow u₂ (1 + j₁.1) * frobPow u₁ 3) else 0) 1 top = 0 := by
      split_ifs <;> simp [trunc_apply]
    rw [h0, add_zero]
    by_cases hsum : top.1 = j₁.1 + j₂.1
    · have hsum2 : top.1 = j₂.1 + j₁.1 := by omega
      rw [if_pos hsum, if_pos hsum2, ← htr_frob (frobPow u₁ j₂.1 * u₂) (1 + j₁.1),
        frobPow_map_mul, frobPow_add_exp,
        show j₂.1 + (1 + j₁.1) = d + 3 by dsimp [top] at hsum; omega,
        frobPow_add_period hd0, mul_comm]
    · have hsum2 : top.1 ≠ j₂.1 + j₁.1 := by omega
      rw [if_neg hsum, if_neg hsum2]
  · simp only [basisMul, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte,
      add_apply, trunc_apply, false_and, zero_add]
    by_cases hsum : top.1 = j₁.1 + j₂.1 + 1
    · have hsum2 : top.1 = j₂.1 + j₁.1 + 1 := by omega
      have hpar : j₁.1 % 2 = 1 ↔ j₂.1 % 2 = 1 := by
        dsimp [top] at hsum; rcases hodd with ⟨q, rfl⟩; omega
      by_cases hp : j₁.1 % 2 = 1
      · have hp2 : j₂.1 % 2 = 1 := hpar.mp hp
        rw [if_pos hp, if_pos hp2, trunc_apply, trunc_apply, if_pos ⟨rfl, hsum⟩,
          if_pos ⟨rfl, hsum2⟩, ← htr_frob (frobPow u₁ (1 + j₂.1) * u₂) (1 + j₁.1),
          frobPow_map_mul, frobPow_add_exp,
          show 1 + j₂.1 + (1 + j₁.1) = d + 3 by dsimp [top] at hsum; omega,
          frobPow_add_period hd0, mul_comm]
      · have hp2 : j₂.1 % 2 ≠ 1 := mt hpar.mpr hp
        simp [hp, hp2]
    · have hsum2 : top.1 ≠ j₂.1 + j₁.1 + 1 := by omega
      split_ifs <;> simp [trunc_apply, hsum, hsum2]

/-- For odd `d ≥ 1`, `nakayamaAut d` (`ν_d(x^i y^j u) = x^i y^j u⁸`) satisfies the exact Frobenius
Nakayama identity `λ_d(a b) = λ_d(b ν_d(a))` for all `a, b ∈ FrobAlg d`. -/
theorem frobeniusForm_nakayama_of_odd {d : ℕ} [NeZero d] (hodd : Odd d)
    (a b : FrobAlg d) :
    frobeniusForm d (a * b) = frobeniusForm d (b * nakayamaAut d a) := by
  have hbasis := frobeniusForm_nakayama_single (d := d) hodd
  have hnak_single : ∀ i j u, nakayamaAut d (single i j u) = single i j (frobPow u 3) := by
    intro i j u; ext i' j'
    change frobPow (single i j u i' j') 3 = single i j (frobPow u 3) i' j'
    simp only [single_apply]; split_ifs <;> simp [frobPow_map_zero]
  have hnak_a : nakayamaAut d a = ∑ i₁ : Fin 2, ∑ j₁ : Fin (d + 3),
      single i₁ j₁ (frobPow (a i₁ j₁) 3) := by
    conv_lhs => rw [decomp a]
    simp only [map_sum, hnak_single]
  have hexp : ∀ x y : FrobAlg d, frobeniusForm d (x * y) =
      ∑ i₁ : Fin 2, ∑ j₁ : Fin (d + 3), ∑ i₂ : Fin 2, ∑ j₂ : Fin (d + 3),
        frobeniusForm d (single i₁ j₁ (x i₁ j₁) * single i₂ j₂ (y i₂ j₂)) := by
    intro x y
    rw [mul_eq_mulDef, mulDef, map_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun j₂ _ => by rw [single_mul]
  rw [hexp a b, hexp b (nakayamaAut d a)]
  have hnak_ap : ∀ i j, (nakayamaAut d a) i j = frobPow (a i j) 3 := fun _ _ => rfl
  simp only [hnak_ap]
  calc ∑ i₁ : Fin 2, ∑ j₁ : Fin (d + 3), ∑ i₂ : Fin 2, ∑ j₂ : Fin (d + 3),
        frobeniusForm d (single i₁ j₁ (a i₁ j₁) * single i₂ j₂ (b i₂ j₂))
      = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin (d + 3), ∑ j₂ : Fin (d + 3),
        frobeniusForm d (single i₂ j₂ (b i₂ j₂) * single i₁ j₁ (frobPow (a i₁ j₁) 3)) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ => hbasis i₁ j₁ _ i₂ j₂ _
    _ = ∑ i₂ : Fin 2, ∑ i₁ : Fin 2, ∑ j₂ : Fin (d + 3), ∑ j₁ : Fin (d + 3),
        frobeniusForm d (single i₂ j₂ (b i₂ j₂) * single i₁ j₁ (frobPow (a i₁ j₁) 3)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm

/-- Every `FrobAlg d` (`d ≥ 1`) is both left and right self-injective. -/
theorem selfInjective_frobAlg (d : ℕ) [NeZero d] :
    Module.Injective (FrobAlg d) (FrobAlg d) ∧ Module.Injective (FrobAlg d)ᵐᵒᵖ (FrobAlg d) :=
  selfInjective_of_frobeniusForm (ZMod 2) (FrobAlg d) (frobeniusForm d)
    (frobeniusForm_nondegenerate d)

instance instLeftSelfInjective (d : ℕ) [NeZero d] : Module.Injective (FrobAlg d) (FrobAlg d) :=
  (selfInjective_frobAlg d).1

instance instRightSelfInjective (d : ℕ) [NeZero d] :
    Module.Injective (FrobAlg d)ᵐᵒᵖ (FrobAlg d) :=
  (selfInjective_frobAlg d).2

/-! ### Section 4: Exact Center and Period-`6` `HH¹` Classification of `FrobAlg d` -/

private lemma primitive_frobPow_ne_one {d : ℕ} (hd : d ≠ 0) {m : ℕ} (hm : m % d ≠ 0) :
    ∃ u : GaloisField 2 d, frobPow u m ≠ u := by
  classical
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  let r := m % d
  have hr0 : 0 < r := Nat.pos_of_ne_zero hm
  have hrd : r < d := Nat.mod_lt m (Nat.pos_of_ne_zero hd)
  let P : (GaloisField 2 d)[X] := X ^ (2 ^ r) + X
  have hPne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (GaloisField 2 d)[X] => q.coeff (2 ^ r)) h0
    have hne : 1 ≠ 2 ^ r := ne_of_lt (Nat.one_lt_two_pow (by omega))
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, ↓reduceIte,
      hne, add_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hdeg' : P.natDegree ≤ 2 ^ r := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · rw [Polynomial.natDegree_X]; exact Nat.one_le_two_pow
  have hlt : P.roots.toFinset.card < Fintype.card (GaloisField 2 d) := by
    have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd]
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 ^ r := hdeg'
      _ < 2 ^ d := Nat.pow_lt_pow_right (by omega) hrd
      _ = Fintype.card (GaloisField 2 d) := hcard.symm
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show P.roots.toFinset.card < (Finset.univ : Finset (GaloisField 2 d)).card by
      rwa [Finset.card_univ])
  refine ⟨u, fun heq => hu ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
  simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  change frobPow u r + u = 0
  rw [← frobPow_mod hd u m, heq, gf2_add_self]

private lemma weight_support {d : ℕ} [hd : NeZero d] {a : FrobAlg d} {w : ℕ}
    (ha : ∀ u : GaloisField 2 d, constL u * a = a * constL (frobPow u w))
    (i : Fin 2) (j : Fin (d + 3)) (hij : (i.1 + j.1) % d ≠ w % d) : a i j = 0 := by
  have hd0 : d ≠ 0 := hd.out
  by_contra hne
  have hcoeff : ∀ u : GaloisField 2 d,
      frobPow u (i.1 + j.1) * a i j = a i j * frobPow u w := by
    intro u
    have h1 : (constL u * a) i j = frobPow u (i.1 + j.1) * a i j := by
      conv_lhs => rw [decomp a]
      simp only [Finset.mul_sum, constL_mul_single, sum_apply, single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Ne.symm hj']
        · simp
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hi']
      · simp
    have h2 : (a * constL (frobPow u w)) i j = a i j * frobPow u w := by
      conv_lhs => rw [decomp a]
      simp only [Finset.sum_mul, single_mul_constL, sum_apply, single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Ne.symm hj']
        · simp
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hi']
      · simp
    rw [← h1, ← h2, ha u]
  let m := (i.1 + j.1) % d + d - w % d
  have hm : m % d ≠ 0 := by
    have h1 := Nat.mod_lt (i.1 + j.1) (Nat.pos_of_ne_zero hd0)
    have h2 := Nat.mod_lt w (Nat.pos_of_ne_zero hd0)
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    have hm_pos : 0 < m := by dsimp [m]; omega
    have hm_lt : m < 2 * d := by dsimp [m]; omega
    have hq1 : q = 1 := by
      rcases q with _ | _ | q'
      · omega
      · rfl
      · have : d * (q' + 1 + 1) ≥ 2 * d := by
          calc d * (q' + 1 + 1) = d * q' + 2 * d := by ring
            _ ≥ 2 * d := Nat.le_add_left _ _
        omega
    subst hq1
    exact hij (by dsimp [m] at hq; omega)
  obtain ⟨v, hv⟩ := primitive_frobPow_ne_one hd0 hm
  obtain ⟨u, rfl⟩ := frobPow_surjective hd0 (w % d) v
  have hc := hcoeff u
  rw [mul_comm (a i j)] at hc
  have hfeq : frobPow (frobPow u (w % d)) m = frobPow u (w % d) := by
    have hcancel := mul_right_cancel₀ hne hc
    rw [frobPow_add_exp]
    have hmod : (w % d + m) % d = (i.1 + j.1) % d := by
      have h1 := Nat.mod_lt (i.1 + j.1) (Nat.pos_of_ne_zero hd0)
      have h2 := Nat.mod_lt w (Nat.pos_of_ne_zero hd0)
      have : w % d + m = d + (i.1 + j.1) % d := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h1]
    rw [frobPow_mod hd0 u (w % d + m), hmod, ← frobPow_mod hd0 u (i.1 + j.1), hcancel,
      frobPow_mod hd0 u w]
  exact hv hfeq

private lemma weight_iff {d : ℕ} [hd : NeZero d] (a : FrobAlg d) (w : ℕ) :
    (∀ u : GaloisField 2 d, constL u * a = a * constL (frobPow u w)) ↔
      ∀ i j, (i.1 + j.1) % d ≠ w % d → a i j = 0 := by
  have hd0 : d ≠ 0 := hd.out
  refine ⟨fun ha i j hij => weight_support ha i j hij, fun hsupp u => ?_⟩
  conv_lhs => rw [decomp a]
  conv_rhs => rw [decomp a]
  simp only [Finset.mul_sum, Finset.sum_mul, constL_mul_single, single_mul_constL]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : (i.1 + j.1) % d = w % d
  · rw [frobPow_mod hd0 u (i.1 + j.1), hij, ← frobPow_mod hd0 u w, mul_comm]
  · simp [hsupp i j hij]

private lemma mem_center_iff_gens {d : ℕ} [NeZero d] (a : FrobAlg d) :
    a ∈ Subalgebra.center (ZMod 2) (FrobAlg d) ↔
      (∀ u : GaloisField 2 d, constL u * a = a * constL u) ∧
      genX d * a = a * genX d ∧ genY d * a = a * genY d := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun h => ⟨fun u => h (constL u), h (genX d), h (genY d)⟩, ?_⟩
  rintro ⟨hL, hX, hY⟩ b
  have hpowY : ∀ k : ℕ, genY d ^ k * a = a * genY d ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hY, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  conv_lhs => rw [decomp b]
  conv_rhs => rw [decomp b]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [single_eq_gen]
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, one_mul]
    rw [mul_assoc, hL, ← mul_assoc, hpowY, mul_assoc]
  · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
    calc genX d * genY d ^ j.1 * constL (b 1 j) * a
        = genX d * genY d ^ j.1 * (constL (b 1 j) * a) := by rw [mul_assoc]
      _ = genX d * (genY d ^ j.1 * a) * constL (b 1 j) := by rw [hL]; simp only [mul_assoc]
      _ = (genX d * a) * genY d ^ j.1 * constL (b 1 j) := by rw [hpowY]; simp only [mul_assoc]
      _ = a * (genX d * genY d ^ j.1 * constL (b 1 j)) := by rw [hX]; simp only [mul_assoc]

private lemma comm_single_genX {d : ℕ} [NeZero d] (i : Fin 2) (j : Fin (d + 3))
    (u : GaloisField 2 d) :
    single i j u * genX d + genX d * single i j u =
      (if i = 0 then single 1 j (u + u ^ 2)
        else (if j.1 = 0 then trunc 0 (d + 2) (u + u ^ 2) else 0)) +
      (if j.1 % 2 = 1 then trunc i (j.1 + 1) (u ^ 2) else 0) := by
  have aux : ∀ (i₀ : Fin 2), (i₀ = 0 ∨ i₀ = 1) →
      single i₀ j u * genX d + genX d * single i₀ j u =
        (if i₀ = 0 then single 1 j (u + u ^ 2)
          else (if j.1 = 0 then trunc 0 (d + 2) (u + u ^ 2) else 0)) +
        (if j.1 % 2 = 1 then trunc i₀ (j.1 + 1) (u ^ 2) else 0) := by
    rintro _ (rfl | rfl)
    · rw [genX, single_mul, single_mul]
      simp only [basisMul, Fin.isValue, one_ne_zero, ↓reduceIte, frobPow_one, mul_one,
        frobPow_map_one, one_mul, Fin.val_zero, zero_add, add_zero, trunc_coe, single_add]
      abel
    · rw [genX, single_mul, single_mul]
      simp only [basisMul, Fin.isValue, one_ne_zero, ↓reduceIte, frobPow_one, mul_one,
        frobPow_map_one, one_mul, Fin.val_zero, add_zero, show (0 : ℕ) % 2 ≠ 1 by omega]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, add_zero, show (0 : ℕ) % 2 ≠ 1 by omega, ← trunc_add]
        rw [add_comm (u ^ 2) u]
      · simp only [hj0, ↓reduceIte, trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + j.1),
          zero_add, add_zero]
  exact aux i (by fin_cases i <;> simp)

private lemma comm_single_genY {d : ℕ} [NeZero d] (i : Fin 2) (j : Fin (d + 3))
    (u : GaloisField 2 d) :
    single i j u * genY d + genY d * single i j u =
      trunc i (j.1 + 1) (u + u ^ 2) + (if i = 1 then trunc 0 (j.1 + 2) u else 0) := by
  have aux : ∀ (i₀ : Fin 2), (i₀ = 0 ∨ i₀ = 1) →
      single i₀ j u * genY d + genY d * single i₀ j u =
        trunc i₀ (j.1 + 1) (u + u ^ 2) + (if i₀ = 1 then trunc 0 (j.1 + 2) u else 0) := by
    rintro _ (rfl | rfl)
    · rw [genY, single_mul, single_mul]
      simp only [basisMul, Fin.isValue, ↓reduceIte, frobPow_one, mul_one, frobPow_map_one, one_mul,
        zero_ne_one, add_zero, Fin.val_one, add_comm 1 j.1, ← trunc_add, add_comm (u ^ 2) u]
    · rw [genY, single_mul, single_mul]
      simp only [basisMul, Fin.isValue, ↓reduceIte, frobPow_one, mul_one, one_ne_zero,
        frobPow_map_one, one_mul, Fin.val_one, show (1 : ℕ) % 2 = 1 from rfl, add_comm 1 j.1,
        show j.1 + 1 + 1 = j.1 + 2 by omega]
      rw [← add_assoc, ← trunc_add, add_comm (u ^ 2) u]
  exact aux i (by fin_cases i <;> simp)

private lemma weight0_decomp_ge3 {d : ℕ} [NeZero d] (hd : 3 ≤ d) {a : FrobAlg d}
    (ha : ∀ u : GaloisField 2 d, constL u * a = a * constL u) :
    a = single 0 0 (a 0 0) + single 0 ⟨d, by omega⟩ (a 0 ⟨d, by omega⟩) +
      single 1 ⟨d - 1, by omega⟩ (a 1 ⟨d - 1, by omega⟩) +
      (if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0) := by
  have ha' : ∀ i j, (i.1 + j.1) % d ≠ 0 → a i j = 0 := by
    have := (weight_iff a 0).mp (by simpa [frobPow_zero] using ha)
    simpa using this
  ext i j
  by_cases h3 : d = 3
  · subst h3
    fin_cases i <;> fin_cases j <;> simp_all [single]
  · simp only [h3, ↓reduceDIte, add_zero]
    fin_cases i
    · by_cases h0 : j.1 = 0
      · have hj0 : j = 0 := Fin.ext h0
        rw [hj0]; simp [single, Fin.ext_iff, show (0 : ℕ) ≠ d by omega]
      · by_cases h1 : j.1 = d
        · have hjd : j = ⟨d, by omega⟩ := Fin.ext h1
          rw [hjd]; simp [single, Fin.ext_iff, show d ≠ 0 by omega]
        · have hmod : (0 + j.1) % d ≠ 0 := by
            rw [zero_add]; intro hm
            rcases Nat.dvd_of_mod_eq_zero hm with ⟨q, hq⟩
            have hj2 := j.2
            rcases q with _ | _ | q
            · omega
            · omega
            · have : d * (q + 1 + 1) ≥ 2 * d := by
                calc d * (q + 1 + 1) = d * q + 2 * d := by ring
                  _ ≥ 2 * d := Nat.le_add_left _ _
              omega
          simp [ha' 0 j hmod, single, Fin.ext_iff, h0, h1]
    · by_cases h1 : j.1 = d - 1
      · have hjd : j = ⟨d - 1, by omega⟩ := Fin.ext h1
        rw [hjd]; simp [single]
      · have hmod : (1 + j.1) % d ≠ 0 := by
          intro hm
          rcases Nat.dvd_of_mod_eq_zero hm with ⟨q, hq⟩
          have hj2 := j.2
          rcases q with _ | _ | q
          · omega
          · omega
          · have : d * (q + 1 + 1) ≥ 2 * d := by
              calc d * (q + 1 + 1) = d * q + 2 * d := by ring
                _ ≥ 2 * d := Nat.le_add_left _ _
            omega
        have hne : j ≠ ⟨d - 1, by omega⟩ := fun he => h1 (congrArg Fin.val he)
        simp [ha' 1 j hmod, single, hne]

/-- Exact `𝔽₂`-dimension of the center `Z(FrobAlg d)` for every `d ≥ 1`:
`5` for `d ∈ {1, 2}`, `4` for `d = 3`, `3` for even `d ≥ 4`, and `1` for odd `d ≥ 5`. -/
theorem finrank_center_frobAlg (d : ℕ) (hd : 1 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg d)) =
      if d ≤ 2 then 5 else if d = 3 then 4 else if 2 ∣ d then 3 else 1 := by
  classical
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  let : Fintype (Subalgebra.center (ZMod 2) (FrobAlg d)) := Fintype.ofFinite _
  have hcard_iff : ∀ k : ℕ,
      Fintype.card (Subalgebra.center (ZMod 2) (FrobAlg d)) = 2 ^ k →
      Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg d)) = k := by
    intro k hk
    have hmod := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := Subalgebra.center (ZMod 2) (FrobAlg d))
    rw [Nat.card_eq_fintype_card, hk, Nat.card_eq_fintype_card, ZMod.card 2] at hmod
    exact Nat.pow_right_injective (by omega) hmod.symm
  have hcomm_iff : ∀ x y : FrobAlg d, x * y = y * x ↔ y * x + x * y = 0 := fun x y => by
    constructor <;> intro h
    · rw [h, add_self]
    · calc x * y = y * x + (y * x + x * y) := by rw [← add_assoc, add_self, zero_add]
        _ = y * x := by rw [h, add_zero]
  have hf2_card : Fintype.card {u : GaloisField 2 d // u + u ^ 2 = 0} = 2 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun u : GaloisField 2 d => u + u ^ 2 = 0) = {0, 1} := by
      ext u; simp [add_sq_eq_zero_iff]
    rw [this, Finset.card_pair zero_ne_one]
  by_cases hd1 : d = 1
  · subst hd1
    simp only [show (1 : ℕ) ≤ 2 by omega, ↓reduceIte]
    apply hcard_iff 5
    have hgf1 : ∀ u : GaloisField 2 1, u + u ^ 2 = 0 := fun u => by
      have := frobPow_card one_ne_zero u
      rw [frobPow_one] at this
      rw [this, gf2_add_self]
    have hcardL : Fintype.card (GaloisField 2 1) = 2 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 one_ne_zero]; rfl
    have hmem : ∀ a : FrobAlg 1, a ∈ Subalgebra.center (ZMod 2) (FrobAlg 1) ↔
        a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 1 1 = 0 := by
      intro a
      rw [mem_center_iff_gens, hcomm_iff (genX 1) a, hcomm_iff (genY 1) a]
      have hL : ∀ u : GaloisField 2 1, constL u * a = a * constL u := fun u => by
        refine (weight_iff a 0).mpr (fun i j h => by omega) u |> fun h => by
          simpa [frobPow_zero] using h
      have hsum1 : ∀ g : FrobAlg 1, a * g + g * a =
          ∑ i : Fin 2, ∑ j : Fin 4, (single i j (a i j) * g + g * single i j (a i j)) :=
        fun g => by
          conv_lhs => rw [decomp a]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hx : a * genX 1 + genX 1 * a =
          single 0 2 ((a 0 1) ^ 2) + single 1 2 ((a 1 1) ^ 2) := by
        rw [hsum1, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [comm_single_genX, hgf1, trunc]
      have hy : a * genY 1 + genY 1 * a =
          single 0 2 (a 1 0) + single 0 3 (a 1 1) := by
        rw [hsum1, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
        simp [comm_single_genY, hgf1, trunc, show ¬ (5 < 4) by omega]
      simp only [hL, forall_const, true_and, hx, hy]
      constructor
      · rintro ⟨h1, h2⟩
        have hc1 : (a 0 1) ^ 2 = 0 := by simpa [single] using congrFun (congrFun h1 0) 2
        have hc2 : a 1 0 = 0 := by simpa [single] using congrFun (congrFun h2 0) 2
        have hc3 : a 1 1 = 0 := by simpa [single] using congrFun (congrFun h2 0) 3
        exact ⟨eq_zero_of_pow_eq_zero hc1, hc2, hc3⟩
      · rintro ⟨h01, h10, h11⟩; simp [h01, h10, h11]
    let e : Subalgebra.center (ZMod 2) (FrobAlg 1) ≃ (Fin 5 → GaloisField 2 1) :=
      { toFun := fun ⟨a, _⟩ k => match k with
          | 0 => a 0 0 | 1 => a 0 2 | 2 => a 0 3 | 3 => a 1 2 | 4 => a 1 3
        invFun := fun v => ⟨fun i j => match i, j with
          | 0, 0 => v 0 | 0, 2 => v 1 | 0, 3 => v 2 | 1, 2 => v 3 | 1, 3 => v 4 | _, _ => 0,
          (hmem _).mpr ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨a, ha⟩ => by
          obtain ⟨h01, h10, h11⟩ := (hmem a).mp ha
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]
        right_inv := fun v => by ext k; fin_cases k <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hcardL]
  · by_cases hd2 : d = 2
    · subst hd2
      simp only [le_refl, ↓reduceIte]
      apply hcard_iff 5
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : GaloisField 2 2, v₀ + v₀ ^ 2 = 1 :=
        (exists_add_sq_eq_iff (by omega) 1).mpr (by
          rw [frobTrace_one]; exact CharP.cast_eq_zero _ 2)
      have hsol_card : Fintype.card
          {p : GaloisField 2 2 × GaloisField 2 2 // p.2 + p.2 ^ 2 = 0 ∧ p.1 + p.1 ^ 2 = p.2} =
          4 := by
        let S := {u : GaloisField 2 2 // u + u ^ 2 = 0}
        let eqv : {p : GaloisField 2 2 × GaloisField 2 2 //
            p.2 + p.2 ^ 2 = 0 ∧ p.1 + p.1 ^ 2 = p.2} ≃ S × S :=
          { toFun := fun ⟨⟨u, z⟩, hz, hu⟩ =>
              ⟨⟨z, hz⟩, ⟨u + z * v₀, by
                have h2z : z * v₀ ^ 2 + z * v₀ ^ 2 = 0 := gf2_add_self _
                rw [add_pow_char, mul_pow]
                calc u + z * v₀ + (u ^ 2 + z ^ 2 * v₀ ^ 2)
                    = (u + u ^ 2) + z * (v₀ + v₀ ^ 2) + (z + z ^ 2) * v₀ ^ 2 := by
                        rw [mul_add, add_mul]; abel_nf
                        rw [show (2 : ℤ) • (z * v₀ ^ 2) = z * v₀ ^ 2 + z * v₀ ^ 2 from
                          two_zsmul _, h2z, add_zero]
                  _ = 0 := by rw [hu, hz, hv₀, mul_one, zero_mul, add_zero, gf2_add_self]⟩⟩
            invFun := fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ =>
              ⟨⟨w + z * v₀, z⟩, hz, by
                have hz2 : z ^ 2 = z := by
                  rcases add_sq_eq_zero_iff.mp hz with rfl | rfl <;> simp
                rw [add_pow_char, mul_pow, hz2, show w + z * v₀ + (w ^ 2 + z * v₀ ^ 2) =
                  (w + w ^ 2) + z * (v₀ + v₀ ^ 2) by ring, hw, hv₀, zero_add, mul_one]⟩
            left_inv := fun ⟨⟨u, z⟩, _, _⟩ => by
              apply Subtype.ext; simp [add_assoc, gf2_add_self]
            right_inv := fun ⟨⟨z, _⟩, ⟨w, _⟩⟩ => by
              ext <;> simp [add_assoc, gf2_add_self] }
        rw [Fintype.card_congr eqv, Fintype.card_prod, hf2_card]
      have hmem : ∀ a : FrobAlg 2, a ∈ Subalgebra.center (ZMod 2) (FrobAlg 2) ↔
          a 0 1 = 0 ∧ a 0 3 = 0 ∧ a 1 0 = 0 ∧ a 1 2 = 0 ∧ a 1 4 = 0 ∧
          a 0 0 + (a 0 0) ^ 2 = 0 ∧
          (a 1 1 + (a 1 1) ^ 2 = 0 ∧ a 0 2 + (a 0 2) ^ 2 = a 1 1) ∧
          (a 1 3 + (a 1 3) ^ 2 = 0 ∧ a 0 4 + (a 0 4) ^ 2 = a 1 3) := by
        intro a
        rw [mem_center_iff_gens, hcomm_iff (genX 2) a, hcomm_iff (genY 2) a]
        have hw0 : (∀ u, constL u * a = a * constL u) ↔
            a 0 1 = 0 ∧ a 0 3 = 0 ∧ a 1 0 = 0 ∧ a 1 2 = 0 ∧ a 1 4 = 0 := by
          rw [show (∀ u, constL u * a = a * constL u) ↔
            ∀ u, constL u * a = a * constL (frobPow u 0) by simp [frobPow_zero], weight_iff]
          constructor
          · intro h
            refine ⟨h 0 1 ?_, h 0 3 ?_, h 1 0 ?_, h 1 2 ?_, h 1 4 ?_⟩ <;> simp
          · rintro ⟨h01, h03, h10, h12, h14⟩ i j hij
            fin_cases i <;> fin_cases j <;> simp_all
        have hsum_comm : ∀ g : FrobAlg 2, a * g + g * a =
            ∑ i : Fin 2, ∑ j : Fin 5, (single i j (a i j) * g + g * single i j (a i j)) :=
          fun g => by
            conv_lhs => rw [decomp a]
            simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hexpand2 : ∀ (h01 : a 0 1 = 0) (h03 : a 0 3 = 0) (h10 : a 1 0 = 0)
            (h12 : a 1 2 = 0) (h14 : a 1 4 = 0),
            (a * genX 2 + genX 2 * a =
              single 1 0 (a 0 0 + (a 0 0) ^ 2) +
              single 1 2 (a 0 2 + (a 0 2) ^ 2 + (a 1 1) ^ 2) +
              single 1 4 (a 0 4 + (a 0 4) ^ 2 + (a 1 3) ^ 2)) ∧
            (a * genY 2 + genY 2 * a =
              single 0 1 (a 0 0 + (a 0 0) ^ 2) +
              single 0 3 (a 0 2 + (a 0 2) ^ 2 + a 1 1) +
              single 1 2 (a 1 1 + (a 1 1) ^ 2) +
              single 1 4 (a 1 3 + (a 1 3) ^ 2)) := by
          intro h01 h03 h10 h12 h14
          constructor
          · rw [hsum_comm, Fin.sum_univ_two, Fin.sum_univ_five, Fin.sum_univ_five]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [comm_single_genX, h01, h03, h10, h12, h14, single, trunc]
          · rw [hsum_comm, Fin.sum_univ_two, Fin.sum_univ_five, Fin.sum_univ_five]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [comm_single_genY, h01, h03, h10, h12, h14, single, trunc]
        rw [hw0]
        constructor
        · rintro ⟨⟨h01, h03, h10, h12, h14⟩, hx, hy⟩
          obtain ⟨hxe, hye⟩ := hexpand2 h01 h03 h10 h12 h14
          rw [hxe] at hx; rw [hye] at hy
          have e00 : a 0 0 + (a 0 0) ^ 2 = 0 := by simpa [single] using congrFun (congrFun hx 1) 0
          have e11 : a 1 1 + (a 1 1) ^ 2 = 0 := by simpa [single] using congrFun (congrFun hy 1) 2
          have e02 : a 0 2 + (a 0 2) ^ 2 + a 1 1 = 0 := by
            simpa [single] using congrFun (congrFun hy 0) 3
          have e13 : a 1 3 + (a 1 3) ^ 2 = 0 := by simpa [single] using congrFun (congrFun hy 1) 4
          have e04 : a 0 4 + (a 0 4) ^ 2 + (a 1 3) ^ 2 = 0 := by
            simpa [single] using congrFun (congrFun hx 1) 4
          have h13sq : (a 1 3) ^ 2 = a 1 3 := by
            rcases add_sq_eq_zero_iff.mp e13 with h | h <;> simp [h]
          rw [h13sq] at e04
          have h02' : a 0 2 + (a 0 2) ^ 2 = a 1 1 := by
            calc a 0 2 + (a 0 2) ^ 2 = a 0 2 + (a 0 2) ^ 2 + a 1 1 + a 1 1 := by
                  rw [add_assoc, gf2_add_self, add_zero]
              _ = a 1 1 := by rw [e02, zero_add]
          have h04' : a 0 4 + (a 0 4) ^ 2 = a 1 3 := by
            calc a 0 4 + (a 0 4) ^ 2 = a 0 4 + (a 0 4) ^ 2 + a 1 3 + a 1 3 := by
                  rw [add_assoc, gf2_add_self, add_zero]
              _ = a 1 3 := by rw [e04, zero_add]
          exact ⟨h01, h03, h10, h12, h14, e00, ⟨e11, h02'⟩, ⟨e13, h04'⟩⟩
        · rintro ⟨h01, h03, h10, h12, h14, e00, ⟨e11, e02⟩, ⟨e13, e04⟩⟩
          obtain ⟨hxe, hye⟩ := hexpand2 h01 h03 h10 h12 h14
          have h11sq : (a 1 1) ^ 2 = a 1 1 := by
            rcases add_sq_eq_zero_iff.mp e11 with h | h <;> simp [h]
          have h13sq : (a 1 3) ^ 2 = a 1 3 := by
            rcases add_sq_eq_zero_iff.mp e13 with h | h <;> simp [h]
          refine ⟨⟨h01, h03, h10, h12, h14⟩, ?_, ?_⟩
          · rw [hxe, e00, e02, e04, h11sq, h13sq]; simp [gf2_add_self]
          · rw [hye, e00, e11, e02, e13]; simp [gf2_add_self]
      let P := {p : GaloisField 2 2 × GaloisField 2 2 //
        p.2 + p.2 ^ 2 = 0 ∧ p.1 + p.1 ^ 2 = p.2}
      let e : Subalgebra.center (ZMod 2) (FrobAlg 2) ≃
          {u : GaloisField 2 2 // u + u ^ 2 = 0} × P × P :=
        { toFun := fun ⟨a, ha⟩ =>
            ⟨⟨a 0 0, ((hmem a).mp ha).2.2.2.2.2.1⟩,
             ⟨⟨a 0 2, a 1 1⟩, ((hmem a).mp ha).2.2.2.2.2.2.1⟩,
             ⟨⟨a 0 4, a 1 3⟩, ((hmem a).mp ha).2.2.2.2.2.2.2⟩⟩
          invFun := fun ⟨u0, p1, p2⟩ =>
            ⟨fun i j => match i, j with
              | 0, 0 => u0.1 | 0, 2 => p1.1.1 | 1, 1 => p1.1.2
              | 0, 4 => p2.1.1 | 1, 3 => p2.1.2 | _, _ => 0,
              (hmem _).mpr ⟨rfl, rfl, rfl, rfl, rfl, u0.2, p1.2, p2.2⟩⟩
          left_inv := fun ⟨a, ha⟩ => by
            obtain ⟨h01, h03, h10, h12, h14, _, _, _⟩ := (hmem a).mp ha
            apply Subtype.ext; ext i j
            dsimp only
            fin_cases i <;> fin_cases j <;> simp [h01, h03, h10, h12, h14]
          right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => by
            refine Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, hf2_card, hsol_card]; rfl
    · have hd3 : 3 ≤ d := by omega
      have hnot2 : ¬ d ≤ 2 := by omega
      simp only [hnot2, ↓reduceIte]
      have hcent_ge3 : ∀ a : FrobAlg d, a ∈ Subalgebra.center (ZMod 2) (FrobAlg d) ↔
          (∀ u, constL u * a = a * constL u) ∧
          a 0 0 + (a 0 0) ^ 2 = 0 ∧
          (if 2 ∣ d then
            a 1 ⟨d - 1, by omega⟩ + (a 1 ⟨d - 1, by omega⟩) ^ 2 = 0 ∧
              a 0 ⟨d, by omega⟩ + (a 0 ⟨d, by omega⟩) ^ 2 = a 1 ⟨d - 1, by omega⟩
           else
            a 0 ⟨d, by omega⟩ = 0 ∧ a 1 ⟨d - 1, by omega⟩ = 0) := by
        intro a
        rw [mem_center_iff_gens, hcomm_iff (genX d) a, hcomm_iff (genY d) a]
        refine ⟨fun ⟨hL, hx, hy⟩ => ⟨hL, ?_⟩, fun ⟨hL, hrest⟩ => ⟨hL, ?_⟩⟩
        · have hdec := weight0_decomp_ge3 hd3 hL
          set u := a 0 0
          set v := a 0 ⟨d, by omega⟩
          set z := a 1 ⟨d - 1, by omega⟩
          have hextraX : (if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0) *
              genX d + genX d *
              (if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0) = 0 := by
            split_ifs with h3
            · simp [comm_single_genX, trunc_of_ge _ (by omega : d + 3 ≤ 6)]
            · simp
          have hextraY : (if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0) *
              genY d + genY d *
              (if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0) = 0 := by
            split_ifs with h3
            · simp [comm_single_genY, trunc_of_ge _ (by omega : d + 3 ≤ 6),
                trunc_of_ge _ (by omega : d + 3 ≤ 7)]
            · simp
          have h4comm : ∀ x₁ x₂ x₃ x₄ g : FrobAlg d,
              (x₁ + x₂ + x₃ + x₄) * g + g * (x₁ + x₂ + x₃ + x₄) = 0 →
              x₄ * g + g * x₄ = 0 →
              (x₁ * g + g * x₁) + (x₂ * g + g * x₂) + (x₃ * g + g * x₃) = 0 := by
            intro x₁ x₂ x₃ x₄ g hall h4
            have h : (x₁ + x₂ + x₃ + x₄) * g + g * (x₁ + x₂ + x₃ + x₄) =
                ((x₁ * g + g * x₁) + (x₂ * g + g * x₂) + (x₃ * g + g * x₃)) +
                (x₄ * g + g * x₄) := by simp only [add_mul, mul_add]; abel
            rw [h, h4, add_zero] at hall; exact hall
          have hx' := h4comm _ _ _ _ (genX d) (by rw [← hdec]; exact hx) hextraX
          have hy' := h4comm _ _ _ _ (genY d) (by rw [← hdec]; exact hy) hextraY
          simp only [comm_single_genX, comm_single_genY, Fin.isValue, Fin.val_zero, ↓reduceIte,
            show (0 : ℕ) % 2 ≠ 1 by omega, add_zero, one_ne_zero,
            show d - 1 ≠ 0 by omega, zero_add, zero_ne_one,
            show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at hx' hy'
          have htr : ∀ (i : Fin 2) (k : ℕ) (hk : k < d + 3) (w : GaloisField 2 d),
              trunc (d := d) i k w = single i ⟨k, hk⟩ w := fun _ _ hk _ => dif_pos hk
          rw [htr 0 1 (by omega), htr 0 (d + 1) (by omega), htr 1 d (by omega),
            htr 0 (d + 1) (by omega)] at hy'
          have h1ne : (1 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h
            simp only [Fin.val_one] at this; omega
          have hu0 : u + u ^ 2 = 0 := by
            have := congrFun (congrFun hy' 0) 1
            simpa [single, h1ne] using this
          refine ⟨hu0, ?_⟩
          split_ifs with h2d
          · have hp0 : d % 2 ≠ 1 := by omega
            have hp1 : (d - 1) % 2 = 1 := by omega
            have hz0 : z + z ^ 2 = 0 := by
              have := congrFun (congrFun hy' 1) ⟨d, by omega⟩
              simpa [single] using this
            have hvz : v + v ^ 2 = z := by
              have h : v + v ^ 2 + z = 0 := by
                have := congrFun (congrFun hy' 0) ⟨d + 1, by omega⟩
                simpa [single, h1ne.symm] using this
              calc v + v ^ 2 = v + v ^ 2 + z + z := by rw [add_assoc, gf2_add_self, add_zero]
                _ = z := by rw [h, zero_add]
            exact ⟨hz0, hvz⟩
          · have hp0 : d % 2 = 1 := by omega
            have hp1 : (d - 1) % 2 ≠ 1 := by omega
            simp only [hp0, hp1, ↓reduceIte, add_zero] at hx'
            rw [htr 0 (d + 1) (by omega)] at hx'
            have hv0 : v = 0 := by
              have h : v ^ 2 = 0 := by
                have := congrFun (congrFun hx' 0) ⟨d + 1, by omega⟩
                simpa [single] using this
              exact eq_zero_of_pow_eq_zero h
            have hz0 : z = 0 := by
              have := congrFun (congrFun hy' 0) ⟨d + 1, by omega⟩
              simpa [single, h1ne.symm, hv0] using this
            exact ⟨hv0, hz0⟩
        · rcases hrest with ⟨hu0, hrest⟩
          have hdec := weight0_decomp_ge3 hd3 hL
          have hcombine : ∀ g : FrobAlg d,
              (single 0 0 (a 0 0) * g + g * single 0 0 (a 0 0)) +
              (single 0 ⟨d, by omega⟩ (a 0 ⟨d, by omega⟩) * g +
                g * single 0 ⟨d, by omega⟩ (a 0 ⟨d, by omega⟩)) +
              (single 1 ⟨d - 1, by omega⟩ (a 1 ⟨d - 1, by omega⟩) * g +
                g * single 1 ⟨d - 1, by omega⟩ (a 1 ⟨d - 1, by omega⟩)) +
              ((if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0) * g +
                g * (if h3 : d = 3 then single 1 ⟨5, by omega⟩ (a 1 ⟨5, by omega⟩) else 0)) =
              a * g + g * a := fun g => by
            conv_rhs => rw [hdec]
            simp only [add_mul, mul_add]; abel
          split_ifs at hrest with h2d
          · rcases hrest with ⟨hz0, hvz⟩
            have hzsq : (a 1 ⟨d - 1, by omega⟩) ^ 2 = a 1 ⟨d - 1, by omega⟩ := by
              rcases add_sq_eq_zero_iff.mp hz0 with h | h <;> simp [h]
            have hp0 : d % 2 ≠ 1 := by omega
            have hp1 : (d - 1) % 2 = 1 := by omega
            have hnot3 : d ≠ 3 := by omega
            constructor
            · rw [← hcombine (genX d)]
              simp [hnot3, comm_single_genX, hu0, hp0, hp1, show d - 1 ≠ 0 by omega,
                show d - 1 + 1 = d by omega, show trunc (d := d) 1 d _ = single 1 ⟨d, by omega⟩ _
                  from dif_pos (by omega), hvz, hzsq, ← single_add, gf2_add_self]
            · rw [← hcombine (genY d)]
              simp [hnot3, comm_single_genY, hu0, hz0, hvz, show d - 1 + 1 = d by omega,
                show d - 1 + 2 = d + 1 by omega, ← trunc_add, gf2_add_self]
          · rcases hrest with ⟨hv0, hz0⟩
            constructor
            · rw [← hcombine (genX d), hv0, hz0]
              by_cases h3 : d = 3
              · subst h3
                simp [comm_single_genX, hu0, trunc_of_ge _ (by omega : 3 + 3 ≤ 6)]
              · simp [h3, comm_single_genX, hu0]
            · rw [← hcombine (genY d), hv0, hz0]
              by_cases h3 : d = 3
              · subst h3
                simp [comm_single_genY, hu0, trunc_of_ge _ (by omega : 3 + 3 ≤ 6),
                  trunc_of_ge _ (by omega : 3 + 3 ≤ 7)]
              · simp [h3, comm_single_genY, hu0]
      by_cases h3 : d = 3
      · subst h3
        have : NeZero 3 := inferInstance
        simp only [↓reduceIte]
        apply hcard_iff 4
        have hcardL : Fintype.card (GaloisField 2 3) = 8 := by
          rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by omega)]; rfl
        let e : Subalgebra.center (ZMod 2) (FrobAlg 3) ≃
            {u : GaloisField 2 3 // u + u ^ 2 = 0} × GaloisField 2 3 :=
          { toFun := fun ⟨a, ha⟩ =>
              ⟨⟨a 0 0, ((hcent_ge3 a).mp ha).2.1⟩, a 1 5⟩
            invFun := fun ⟨u0, w⟩ =>
              ⟨single 0 0 u0.1 + single 1 5 w, (hcent_ge3 _).mpr ⟨fun u => by
                simpa [frobPow_zero] using (weight_iff _ 0).mpr
                  (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [single]) u, by
                simp [single, u0.2], by simp [single]⟩⟩
            left_inv := fun ⟨a, ha⟩ => by
              obtain ⟨hL, _, hrest⟩ := (hcent_ge3 a).mp ha
              simp only [show ¬ (2 ∣ 3) by omega, ↓reduceIte] at hrest
              apply Subtype.ext
              exact (weight0_decomp_ge3 (le_refl 3) hL).trans (by
                rw [hrest.1, hrest.2]; simp) |>.symm
            right_inv := fun ⟨u0, w⟩ => by
              refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [single] }
        rw [Fintype.card_congr e, Fintype.card_prod, hf2_card, hcardL]; rfl
      · simp only [h3, ↓reduceIte]
        have hcard_even : 2 ∣ d →
            Fintype.card (Subalgebra.center (ZMod 2) (FrobAlg d)) = 2 ^ 3 := fun h2d => by
          obtain ⟨v₀, hv₀⟩ : ∃ v₀ : GaloisField 2 d, v₀ + v₀ ^ 2 = 1 :=
            (exists_add_sq_eq_iff (by omega) 1).mpr (by
              rcases h2d with ⟨q, rfl⟩
              rw [frobTrace_one, Nat.cast_mul, CharP.cast_eq_zero _ 2, zero_mul])
          have hlin_as : ∀ x z : GaloisField 2 d,
              (x + z * v₀) + (x + z * v₀) ^ 2 =
                (x + x ^ 2) + z * (v₀ + v₀ ^ 2) + (z + z ^ 2) * v₀ ^ 2 := fun x z => by
            rw [add_pow_char, mul_pow, mul_add, add_mul]
            have h2 : z * v₀ ^ 2 + z * v₀ ^ 2 = 0 := gf2_add_self _
            calc x + z * v₀ + (x ^ 2 + z ^ 2 * v₀ ^ 2)
                = x + z * v₀ + (x ^ 2 + z ^ 2 * v₀ ^ 2) + 0 := (add_zero _).symm
              _ = _ := by rw [← h2]; abel
          let S := {u : GaloisField 2 d // u + u ^ 2 = 0}
          have hmk_c : ∀ (u0 z0 w0 : S),
              single (d := d) 0 0 u0.1 + single 0 ⟨d, by omega⟩ (w0.1 + z0.1 * v₀) +
                single 1 ⟨d - 1, by omega⟩ z0.1 ∈ Subalgebra.center (ZMod 2) (FrobAlg d) := by
            intro u0 z0 w0
            set b := single (d := d) 0 0 u0.1 + single 0 ⟨d, by omega⟩ (w0.1 + z0.1 * v₀) +
              single 1 ⟨d - 1, by omega⟩ z0.1
            have hb0 : b 0 0 = u0.1 := by
              simp only [b, add_apply, single_apply, Fin.isValue, true_and, Fin.ext_iff,
                Fin.val_zero, show (0 : ℕ) ≠ d by omega, ↓reduceIte, zero_ne_one, false_and,
                add_zero]
            have hbd : b 0 ⟨d, by omega⟩ = w0.1 + z0.1 * v₀ := by
              simp only [b, add_apply, single_apply, Fin.isValue, true_and, Fin.ext_iff,
                Fin.val_zero, show d ≠ 0 by omega, ↓reduceIte, zero_ne_one, false_and,
                zero_add, add_zero]
            have hb1 : b 1 ⟨d - 1, by omega⟩ = z0.1 := by
              simp only [b, add_apply, single_apply, Fin.isValue, one_ne_zero, false_and,
                ↓reduceIte, true_and, zero_add]
            refine (hcent_ge3 b).mpr ⟨fun u => ?_, by rw [hb0]; exact u0.2, ?_⟩
            · simpa [frobPow_zero] using (weight_iff b 0).mpr (fun i j hij => by
                have e1 : ¬ (i = 0 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; simp at hij
                have e2 : ¬ (i = 0 ∧ j = ⟨d, by omega⟩) := by rintro ⟨rfl, rfl⟩; simp at hij
                have e3 : ¬ (i = 1 ∧ j = ⟨d - 1, by omega⟩) := by
                  rintro ⟨rfl, rfl⟩; simp [show 1 + (d - 1) = d by omega] at hij
                simp [b, single, e1, e2, e3]) u
            · rw [if_pos h2d, hb1, hbd]
              refine ⟨z0.2, ?_⟩
              rw [hlin_as, w0.2, z0.2, hv₀, zero_add, mul_one, zero_mul, add_zero]
          let e : Subalgebra.center (ZMod 2) (FrobAlg d) ≃ S × S × S :=
            { toFun := fun ⟨a, ha⟩ =>
                let h := (hcent_ge3 a).mp ha
                let hp : a 1 ⟨d - 1, by omega⟩ + (a 1 ⟨d - 1, by omega⟩) ^ 2 = 0 ∧
                    a 0 ⟨d, by omega⟩ + (a 0 ⟨d, by omega⟩) ^ 2 = a 1 ⟨d - 1, by omega⟩ := by
                  simpa [h2d] using h.2.2
                ⟨⟨a 0 0, h.2.1⟩, ⟨a 1 ⟨d - 1, by omega⟩, hp.1⟩,
                  ⟨a 0 ⟨d, by omega⟩ + a 1 ⟨d - 1, by omega⟩ * v₀, by
                    rw [hlin_as, hp.2, hp.1, hv₀, mul_one, zero_mul, add_zero, gf2_add_self]⟩⟩
              invFun := fun ⟨u0, z0, w0⟩ => ⟨_, hmk_c u0 z0 w0⟩
              left_inv := fun ⟨a, ha⟩ => by
                have hdec := weight0_decomp_ge3 hd3 ((hcent_ge3 a).mp ha).1
                rw [dif_neg h3, add_zero] at hdec
                apply Subtype.ext
                change single 0 0 (a 0 0) + single 0 ⟨d, by omega⟩
                    (a 0 ⟨d, by omega⟩ + a 1 ⟨d - 1, by omega⟩ * v₀ +
                      a 1 ⟨d - 1, by omega⟩ * v₀) +
                  single 1 ⟨d - 1, by omega⟩ (a 1 ⟨d - 1, by omega⟩) = a
                rw [add_assoc (a 0 ⟨d, by omega⟩), gf2_add_self, add_zero]
                exact hdec.symm
              right_inv := fun ⟨u0, z0, w0⟩ => by
                refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
                  simp [single, Fin.ext_iff, show (0 : ℕ) ≠ d by omega,
                    show d ≠ 0 by omega, add_assoc, gf2_add_self] }
          rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, hf2_card]; rfl
        have hcard_odd : ¬ (2 ∣ d) →
            Fintype.card (Subalgebra.center (ZMod 2) (FrobAlg d)) = 2 ^ 1 := fun h2d => by
          let e : Subalgebra.center (ZMod 2) (FrobAlg d) ≃
              {u : GaloisField 2 d // u + u ^ 2 = 0} :=
            { toFun := fun ⟨a, ha⟩ => ⟨a 0 0, ((hcent_ge3 a).mp ha).2.1⟩
              invFun := fun u0 =>
                ⟨single 0 0 u0.1, (hcent_ge3 _).mpr ⟨fun u => by
                  simpa [frobPow_zero] using (weight_iff _ 0).mpr (fun i j hij => by
                    have h00 : ¬ (i = 0 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; simp at hij
                    simp [single, h00]) u, by simp [single, u0.2], by
                  rw [if_neg h2d]
                  simp [single, Fin.ext_iff, show d ≠ 0 by omega]⟩⟩
              left_inv := fun ⟨a, ha⟩ => by
                obtain ⟨hL, _, hrest⟩ := (hcent_ge3 a).mp ha
                rw [if_neg h2d] at hrest
                have hdec := weight0_decomp_ge3 hd3 hL
                rw [dif_neg h3, add_zero, hrest.1, hrest.2, single_zero, single_zero,
                  add_zero, add_zero] at hdec
                exact Subtype.ext hdec.symm
              right_inv := fun u0 => Subtype.ext (by simp [single]) }
          rw [Fintype.card_congr e, hf2_card, pow_one]
        split_ifs with h2d
        · exact hcard_iff 3 (hcard_even h2d)
        · exact hcard_iff 1 (hcard_odd h2d)

/-! #### Separable Casimir reduction and `𝔽_{2^d}`-bimodule derivations of `FrobAlg d` -/

private noncomputable def bimodDerivations (d : ℕ) [NeZero d] :
    Submodule (ZMod 2) (algebraDerivations (ZMod 2) (FrobAlg d)) where
  carrier := {D | ∀ u : GaloisField 2 d, D.1 (constL u) = 0}
  zero_mem' _ := rfl
  add_mem' ha hb u := by simp [ha u, hb u]
  smul_mem' c D hD u := by simp [hD u]

/-- Separable Casimir decomposition: for every `𝔽₂`-derivation `D` of `FrobAlg d` (`d ≥ 1`),
`w₀ = ∑_{u ≠ 0} u⁻¹ D(u)` satisfies `D(v) = v w₀ - w₀ v` for all `v ∈ 𝔽_{2^d}` (since
`|𝔽_{2^d}ˣ| = 2^d - 1` is odd). -/
private lemma casimir_inner_on_constL {d : ℕ} [hd : NeZero d]
    (D : algebraDerivations (ZMod 2) (FrobAlg d)) :
    ∃ w₀ : FrobAlg d, ∀ v : GaloisField 2 d,
      D.1 (constL v) = constL v * w₀ - w₀ * constL v := by
  classical
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  let S : Finset (GaloisField 2 d) := Finset.univ.erase 0
  let w₀ : FrobAlg d := ∑ u ∈ S, constL u⁻¹ * D.1 (constL u)
  refine ⟨w₀, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hvw : constL v * w₀ = w₀ * constL v +
        (S.card : FrobAlg d) * D.1 (constL v) := by
      have hbij : ∑ s ∈ S, constL s⁻¹ * D.1 (constL (s * v)) =
          constL v * w₀ := by
        simp only [w₀, Finset.mul_sum, ← mul_assoc, constL_mul]
        refine Finset.sum_bij (fun s _ => s * v) ?_ ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hs).1 hv,
            Finset.mem_univ _⟩
        · intro s₁ _ s₂ _ h; exact mul_right_cancel₀ hv h
        · intro u hu
          refine ⟨u * v⁻¹, Finset.mem_erase.mpr
            ⟨mul_ne_zero (Finset.mem_erase.mp hu).1 (inv_ne_zero hv), Finset.mem_univ _⟩, ?_⟩
          rw [mul_assoc, inv_mul_cancel₀ hv, mul_one]
        · intro s hs
          have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
      rw [← hbij]
      have hexp : ∀ s ∈ S,
          constL s⁻¹ * D.1 (constL (s * v)) =
            constL s⁻¹ * D.1 (constL s) * constL v +
            D.1 (constL v) := by
        intro s hs
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        rw [← constL_mul, D.2 (constL s) (constL v), mul_add, ← mul_assoc, ← mul_assoc,
          constL_mul, inv_mul_cancel₀ hs0, constL_one, one_mul]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        nsmul_eq_mul]
    have hcard : (S.card : FrobAlg d) = 1 := by
      have hScard : S.card = 2 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
          ← Nat.card_eq_fintype_card, GaloisField.card 2 d hd.out]
      have hodd : S.card = 2 * (2 ^ (d - 1) - 1) + 1 := by
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.out
        have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
        omega
      change single 0 0 ((S.card : ℕ) : GaloisField 2 d) = single 0 0 1
      rw [hodd, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero _ 2, zero_mul, zero_add,
        Nat.cast_one]
    rw [hcard, one_mul] at hvw
    rw [sub_eq_add', hvw, add_right_comm, add_self, zero_add]

private noncomputable def weight0Subspace (d : ℕ) [NeZero d] : Submodule (ZMod 2) (FrobAlg d) where
  carrier := {w | ∀ u : GaloisField 2 d, constL u * w = w * constL u}
  zero_mem' u := by simp
  add_mem' ha hb u := by simp [mul_add, add_mul, ha u, hb u]
  smul_mem' c w hw u := by
    rw [zmod2_smul_eq]
    split_ifs <;> simp [hw u]

private lemma finrank_outerDerivations_eq_bimod (d : ℕ) [NeZero d] :
    Module.finrank (ZMod 2) (OuterDerivations (ZMod 2) (FrobAlg d)) +
      Module.finrank (ZMod 2) (weight0Subspace d) =
    Module.finrank (ZMod 2) (bimodDerivations d) +
      Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg d)) := by
  have hsup : bimodDerivations d ⊔ innerDerivations (ZMod 2) (FrobAlg d) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro D
    obtain ⟨w₀, hw₀⟩ := casimir_inner_on_constL D
    rw [Submodule.mem_sup]
    refine ⟨D - innerDerivationMap (ZMod 2) (FrobAlg d) w₀, ?_,
      innerDerivationMap (ZMod 2) (FrobAlg d) w₀, LinearMap.mem_range_self _ w₀,
      sub_add_cancel _ _⟩
    intro u
    change D.1 (constL u) -
      (constL u * w₀ - w₀ * constL u) = 0
    rw [hw₀ u, sub_self]
  let f0 : weight0Subspace d →ₗ[ZMod 2] algebraDerivations (ZMod 2) (FrobAlg d) :=
    (innerDerivationMap (ZMod 2) (FrobAlg d)).comp (weight0Subspace d).subtype
  have hinf : bimodDerivations d ⊓ innerDerivations (ZMod 2) (FrobAlg d) = LinearMap.range f0 := by
    ext D
    simp only [Submodule.mem_inf, LinearMap.mem_range, f0, LinearMap.coe_comp,
      Submodule.coe_subtype, Function.comp_apply, Subtype.exists]
    constructor
    · rintro ⟨hbi, w, rfl⟩
      refine ⟨w, fun u => ?_, rfl⟩
      have h0 : constL u * w - w * constL u = 0 := hbi u
      exact sub_eq_zero.mp h0
    · rintro ⟨w, hw, rfl⟩
      exact ⟨fun u => sub_eq_zero.mpr (hw u), w, rfl⟩
  have hker0 : Module.finrank (ZMod 2) (LinearMap.ker f0) =
      Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg d)) := by
    have hle : (Subalgebra.center (ZMod 2) (FrobAlg d)).toSubmodule ≤ weight0Subspace d :=
      fun w hw u => (Subalgebra.mem_center_iff (R := ZMod 2)).mp hw (constL u)
    let e : LinearMap.ker f0 ≃ₗ[ZMod 2] Subalgebra.center (ZMod 2) (FrobAlg d) :=
      { toFun := fun ⟨⟨w, _⟩, hw⟩ =>
          ⟨w, by
            have : w ∈ LinearMap.ker (innerDerivationMap (ZMod 2) (FrobAlg d)) := hw
            rwa [ker_innerDerivationMap] at this⟩
        invFun := fun ⟨w, hw⟩ =>
          ⟨⟨w, hle hw⟩, by
            change w ∈ LinearMap.ker (innerDerivationMap (ZMod 2) (FrobAlg d))
            rwa [ker_innerDerivationMap]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact e.finrank_eq
  have h1 : Module.finrank (ZMod 2) (OuterDerivations (ZMod 2) (FrobAlg d)) +
      Module.finrank (ZMod 2) (innerDerivations (ZMod 2) (FrobAlg d)) =
      Module.finrank (ZMod 2) (algebraDerivations (ZMod 2) (FrobAlg d)) :=
    Submodule.finrank_quotient_add_finrank (innerDerivations (ZMod 2) (FrobAlg d))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (bimodDerivations d)
    (innerDerivations (ZMod 2) (FrobAlg d))
  rw [hsup, finrank_top, hinf] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker f0
  rw [hker0] at h3
  omega

private noncomputable def yPowDer {d : ℕ} [NeZero d] (dy : FrobAlg d) : ℕ → FrobAlg d
  | 0 => 0
  | k + 1 => yPowDer dy k * genY d + genY d ^ k * dy

private lemma yPowDer_eq_sum {d : ℕ} [NeZero d] (dy : FrobAlg d) (k : ℕ) :
    yPowDer dy k = ∑ s ∈ Finset.range k, genY d ^ s * dy * genY d ^ (k - 1 - s) := by
  induction k with
  | zero => simp [yPowDer]
  | succ m ih =>
    rw [yPowDer, ih, Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one,
      Finset.sum_mul]
    refine congrArg (· + genY d ^ m * dy) (Finset.sum_congr rfl fun s hs => ?_)
    have hlt : s < m := Finset.mem_range.mp hs
    rw [mul_assoc, ← pow_succ, show m - 1 - s + 1 = m - s by omega,
      show m + 1 - 1 - s = m - s by omega]

private lemma derivation_genY_pow {d : ℕ} [NeZero d]
    (D : algebraDerivations (ZMod 2) (FrobAlg d)) (k : ℕ) :
    D.1 (genY d ^ k) =
      yPowDer (D.1 (genY d)) k := by
  induction k with
  | zero => rw [pow_zero, derivation_map_one _ _ D.2]; rfl
  | succ m ih => rw [pow_succ, D.2, ih]; rfl

private lemma yPowDer_weight {d : ℕ} [NeZero d] {dy : FrobAlg d}
    (hdy : ∀ u : GaloisField 2 d, constL u * dy = dy * constL (u ^ 2)) (k : ℕ)
    (u : GaloisField 2 d) :
    constL u * yPowDer dy k = yPowDer dy k * constL (frobPow u k) := by
  have hy := (defining_relations d).2.1
  have hypow : ∀ m : ℕ, ∀ v : GaloisField 2 d,
      constL v * genY d ^ m = genY d ^ m * constL (frobPow v m) := fun m => by
    induction m with
    | zero => intro v; simp [frobPow_zero]
    | succ q ih =>
      intro v
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hy, ← mul_assoc, ← pow_succ, ← frobPow_succ]
  induction k with
  | zero => simp [yPowDer]
  | succ m ih =>
    rw [yPowDer, mul_add, add_mul, ← mul_assoc, ih, mul_assoc, hy, ← mul_assoc, ← frobPow_succ,
      ← mul_assoc (constL u), hypow, mul_assoc (genY d ^ m), hdy, ← mul_assoc, ← frobPow_succ]

/-- Valid `(D(x), D(y))` pairs parameterizing `bimodDerivations d`. -/
private def IsValidBimodPair {d : ℕ} [NeZero d] (dx dy : FrobAlg d) : Prop :=
  (∀ u : GaloisField 2 d, constL u * dx = dx * constL (u ^ 2)) ∧
  (∀ u : GaloisField 2 d, constL u * dy = dy * constL (u ^ 2)) ∧
  dx * genX d + genX d * dx + yPowDer dy (d + 2) = 0 ∧
  dy * genX d + genY d * dx + dx * genY d + genX d * dy + yPowDer dy 2 = 0 ∧
  yPowDer dy (d + 3) = 0

private lemma isValidBimodPair_to_der {d : ℕ} [hd : NeZero d] {dx dy : FrobAlg d}
    (hv : IsValidBimodPair dx dy) :
    ∃ D : bimodDerivations d,
      D.1.1 (genX d) = dx ∧
      D.1.1 (genY d) = dy := by
  rcases hv with ⟨hdx, hdy, hrx2, hryx, hrym⟩
  obtain ⟨hxL, hyL, hyx_rel, hx2_rel, hym_rel⟩ := defining_relations d
  have heq0 : ∀ x y : FrobAlg d, x + y = 0 → x = y := fun x y h => by
    calc x = x + y + y := by rw [add_assoc, add_self, add_zero]
      _ = y := by rw [h, zero_add]
  let fTerm : Fin 2 → Fin (d + 3) → GaloisField 2 d → FrobAlg d := fun i j u =>
    (if i = 0 then yPowDer dy j.1 else dx * genY d ^ j.1 + genX d * yPowDer dy j.1) * constL u
  let f : FrobAlg d →ₗ[ZMod 2] FrobAlg d :=
    { toFun := fun a => ∑ i : Fin 2, ∑ j : Fin (d + 3), fTerm i j (a i j)
      map_add' := fun a b => by
        simp only [fTerm, show ∀ i j, (a + b) i j = a i j + b i j from fun _ _ => rfl,
          constL_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        rw [zmod2_smul_eq, RingHom.id_apply, zmod2_smul_eq]
        split_ifs <;> simp [fTerm] }
  have hf_single : ∀ i j u, f (single i j u) = fTerm i j u := fun i j u => by
    change ∑ i', ∑ j', fTerm i' j' (single i j u i' j') = fTerm i j u
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [single]
    · intro j' _ hj'; simp [single, hj', fTerm]
    · simp
    · intro i' _ hi'; simp [single, hi', fTerm]
    · simp
  have hf_trunc : ∀ (i : Fin 2) (k : ℕ) (u : GaloisField 2 d),
      (i = 0 → k ≤ d + 3) → (i = 1 → k < d + 3) →
      f (trunc i k u) =
        (if i = 0 then yPowDer dy k else dx * genY d ^ k + genX d * yPowDer dy k) * constL u := by
    intro i k u h0 h1
    by_cases hk : k < d + 3
    · simp [trunc, hk, hf_single, fTerm]
    · fin_cases i
      · have hkeq : k = d + 3 := by specialize h0 rfl; omega
        subst hkeq; simp [trunc_of_ge 0 (le_refl _), hrym]
      · exact False.elim (hk (h1 rfl))
  have hf_constL : ∀ u, f (constL u) = 0 := fun u => by
    change f (single 0 0 u) = 0; simp [hf_single, fTerm, yPowDer]
  have hf_X : f (genX d) = dx := by
    change f (single 1 0 1) = dx; simp [hf_single, fTerm, yPowDer]
  have hf_Y : f (genY d) = dy := by
    change f (single 0 1 1) = dy; simp [hf_single, fTerm, yPowDer]
  have hleib_L : ∀ a (v : GaloisField 2 d),
      f (a * constL v) = f a * constL v + a * f (constL v) := by
    intro a v
    rw [hf_constL, mul_zero, add_zero]
    conv_lhs => rw [decomp a]
    conv_rhs => rw [decomp a]
    simp only [Finset.sum_mul, map_sum, single_mul_constL, hf_single, fTerm, mul_assoc, constL_mul]
  have hleib_Y : ∀ a, f (a * genY d) = f a * genY d + a * f (genY d) := by
    intro a
    have hleib_Y_single : ∀ (i : Fin 2) (j : Fin (d + 3)) (u : GaloisField 2 d),
        f (single i j u * genY d) = f (single i j u) * genY d + single i j u * dy := by
      intro i j u
      have hmulY : single i j u * genY d = trunc i (j.1 + 1) (u ^ 2) := by
        rw [genY, single_mul]; simp [basisMul, frobPow_one]
      rw [hmulY, hf_single]
      fin_cases i
      · rw [Fin.zero_eta, hf_trunc 0 (j.1 + 1) _ (fun _ => by omega) (by simp)]
        simp only [fTerm, Fin.isValue, ↓reduceIte, yPowDer, add_mul, mul_assoc, hyL,
          single_eq_gen, one_mul, hdy]
      · rw [Fin.mk_one]
        by_cases hj : j.1 + 1 < d + 3
        · rw [hf_trunc 1 (j.1 + 1) _ (by simp) (fun _ => hj)]
          simp only [fTerm, Fin.isValue, one_ne_zero, ↓reduceIte, yPowDer,
            show genY d ^ (j.1 + 1) = genY d ^ j.1 * genY d from pow_succ _ _, add_mul,
            mul_add, mul_assoc, hyL, hdy, single_eq_gen]
          abel
        · have hjeq : j.1 = d + 2 := by omega
          rw [trunc_of_ge 1 (by omega), map_zero]
          simp only [fTerm, Fin.isValue, one_ne_zero, ↓reduceIte, single_eq_gen, hjeq,
            add_mul, mul_assoc, hyL, hdy]
          rw [show genY d ^ (d + 2) * (genY d * constL (u ^ 2)) =
              genY d ^ (d + 3) * constL (u ^ 2) by rw [← mul_assoc, ← pow_succ],
            hym_rel, zero_mul, mul_zero, zero_add,
            show genX d * (yPowDer dy (d + 2) * (genY d * constL (u ^ 2))) +
                genX d * (genY d ^ (d + 2) * (dy * constL (u ^ 2))) =
              genX d * yPowDer dy (d + 3) * constL (u ^ 2) by
              simp only [yPowDer, add_mul, mul_add, mul_assoc],
            hrym, mul_zero, zero_mul]
    rw [hf_Y]
    have hsumY : ∀ x : FrobAlg d, f (x * genY d) =
        ∑ i : Fin 2, ∑ j : Fin (d + 3), f (single i j (x i j) * genY d) := fun x => by
      conv_lhs => rw [decomp x]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul, map_sum]
    rw [hsumY a]
    conv_rhs => rw [decomp a]
    simp only [Finset.sum_mul, map_sum, ← Finset.sum_add_distrib, hleib_Y_single]
  have hyx_pow : ∀ k : ℕ,
      genY d ^ k * genX d = genX d * genY d ^ k +
        (if k % 2 = 1 then genY d ^ (k + 1) else 0) := by
    intro k
    simp only [genY_pow]
    by_cases hk : k < d + 3
    · simp [trunc, hk, genX, single_mul, basisMul, frobPow_map_one]
    · simp [trunc_of_ge 0 (by omega : d + 3 ≤ k), trunc_of_ge 0 (by omega : d + 3 ≤ k + 1)]
  have hyp_add : ∀ m n : ℕ,
      yPowDer dy (m + n) = yPowDer dy m * genY d ^ n + genY d ^ m * yPowDer dy n := by
    intro m n
    induction n with
    | zero => simp [yPowDer]
    | succ q ihq =>
      rw [← add_assoc, yPowDer, ihq, yPowDer, pow_succ, pow_add]
      simp only [add_mul, mul_add, mul_assoc]; abel
  have hyx_der : ∀ k : ℕ,
      yPowDer dy k * genX d + genY d ^ k * dx =
        dx * genY d ^ k + genX d * yPowDer dy k +
        (if k % 2 = 1 then yPowDer dy (k + 1) else 0) := by
    have hrel : dy * genX d + genY d * dx = dx * genY d + genX d * dy + yPowDer dy 2 :=
      heq0 _ _ (by rw [← hryx]; abel)
    intro k
    induction k with
    | zero => simp [yPowDer]
    | succ m ih =>
      calc yPowDer dy (m + 1) * genX d + genY d ^ (m + 1) * dx
          = yPowDer dy m * (genY d * genX d) + genY d ^ m * (dy * genX d + genY d * dx) := by
            rw [yPowDer, pow_succ]; simp only [add_mul, mul_add, mul_assoc]; abel
        _ = yPowDer dy m * (genX d * genY d + genY d ^ 2) +
              genY d ^ m * (dx * genY d + genX d * dy + yPowDer dy 2) := by
            rw [hyx_rel, hrel]
        _ = (yPowDer dy m * genX d + genY d ^ m * dx) * genY d +
              yPowDer dy (m + 2) + (genY d ^ m * genX d) * dy := by
            rw [hyp_add m 2]; simp only [mul_add, add_mul, mul_assoc]; abel
        _ = (dx * genY d ^ m + genX d * yPowDer dy m +
              (if m % 2 = 1 then yPowDer dy (m + 1) else 0)) * genY d +
              yPowDer dy (m + 2) +
              (genX d * genY d ^ m + (if m % 2 = 1 then genY d ^ (m + 1) else 0)) * dy := by
            rw [ih, hyx_pow]
        _ = _ := by
            by_cases hm : m % 2 = 1
            · have hm1 : (m + 1) % 2 ≠ 1 := by omega
              simp only [hm, hm1, ↓reduceIte, add_zero, add_mul, mul_assoc, ← pow_succ]
              have hc : yPowDer dy (m + 1) * genY d + genY d ^ (m + 1) * dy =
                  yPowDer dy (m + 2) := rfl
              calc dx * genY d ^ (m + 1) + genX d * (yPowDer dy m * genY d) +
                    yPowDer dy (m + 1) * genY d + yPowDer dy (m + 2) +
                    (genX d * (genY d ^ m * dy) + genY d ^ (m + 1) * dy)
                  = dx * genY d ^ (m + 1) +
                      genX d * (yPowDer dy m * genY d + genY d ^ m * dy) +
                      ((yPowDer dy (m + 1) * genY d + genY d ^ (m + 1) * dy) +
                        yPowDer dy (m + 2)) := by
                    rw [mul_add]; abel
                _ = dx * genY d ^ (m + 1) + genX d * yPowDer dy (m + 1) := by
                    rw [hc, add_self, add_zero]; rfl
            · have hm1 : (m + 1) % 2 = 1 := by omega
              simp only [hm, hm1, ↓reduceIte, add_zero, add_mul, mul_assoc, ← pow_succ]
              have hdef : yPowDer dy (m + 1) = yPowDer dy m * genY d + genY d ^ m * dy := rfl
              rw [hdef, mul_add]; abel
  have hleib_X_single : ∀ (i : Fin 2) (j : Fin (d + 3)) (u : GaloisField 2 d),
      f (single i j u * genX d) = f (single i j u) * genX d + single i j u * dx := by
    intro i j u
    have hmulX : single i j u * genX d =
        (if i = 0 then single 1 j (u ^ 2) else trunc 0 (d + 2 + j.1) (u ^ 2)) +
        (if j.1 % 2 = 1 then trunc i (j.1 + 1) (u ^ 2) else 0) := by
      fin_cases i <;> simp [genX, single_mul, basisMul, frobPow_one, trunc_coe]
    rw [hmulX, map_add, hf_single]
    have hx2_der : dx * genX d + genX d * dx = yPowDer dy (d + 2) := heq0 _ _ hrx2
    fin_cases i
    · rw [Fin.zero_eta, if_pos rfl, hf_single]
      conv_rhs => rw [single_eq_gen]
      simp only [fTerm, Fin.isValue, ↓reduceIte, one_mul,
        mul_assoc, hxL, hdx]
      have h2 : f (if j.1 % 2 = 1 then trunc 0 (j.1 + 1) (u ^ 2) else 0) =
          (if j.1 % 2 = 1 then yPowDer dy (j.1 + 1) else 0) * constL (u ^ 2) := by
        split_ifs with hp
        · exact hf_trunc 0 (j.1 + 1) (u ^ 2) (fun _ => by omega) (by simp)
        · simp
      have hrhs : yPowDer dy j.1 * (genX d * constL (u ^ 2)) +
          genY d ^ j.1 * (dx * constL (u ^ 2)) =
          (yPowDer dy j.1 * genX d + genY d ^ j.1 * dx) * constL (u ^ 2) := by
        simp only [add_mul, mul_assoc]
      simp only [one_ne_zero, ↓reduceIte]
      rw [h2, ← add_mul, ← hyx_der, hrhs]
    · rw [Fin.mk_one, if_neg one_ne_zero]
      conv_rhs => rw [single_eq_gen]
      simp only [fTerm, Fin.isValue, one_ne_zero, ↓reduceIte,
        add_mul, mul_assoc, hxL, hdx]
      have h1 : f (trunc 0 (d + 2 + j.1) (u ^ 2)) =
          (if j.1 = 0 then yPowDer dy (d + 2) else 0) * constL (u ^ 2) := by
        by_cases hj0 : j.1 = 0
        · rw [hj0, add_zero, if_pos rfl]
          exact hf_trunc 0 (d + 2) (u ^ 2) (fun _ => by omega) (by simp)
        · simp [hj0, trunc_of_ge 0 (by omega : d + 3 ≤ d + 2 + j.1)]
      have h2 : f (if j.1 % 2 = 1 then trunc 1 (j.1 + 1) (u ^ 2) else 0) =
          (if j.1 % 2 = 1 then dx * genY d ^ (j.1 + 1) + genX d * yPowDer dy (j.1 + 1) else 0) *
            constL (u ^ 2) := by
        split_ifs with hp
        · by_cases hlt : j.1 + 1 < d + 3
          · exact hf_trunc 1 (j.1 + 1) (u ^ 2) (by simp) (fun _ => hlt)
          · have hjeq : j.1 = d + 2 := by omega
            rw [trunc_of_ge 1 (by omega), map_zero, hjeq, hym_rel, hrym, mul_zero, mul_zero,
              add_zero, zero_mul]
        · simp
      rw [h1, h2]
      have hrhs : dx * (genY d ^ j.1 * (genX d * constL (u ^ 2))) +
          genX d * (yPowDer dy j.1 * (genX d * constL (u ^ 2))) +
          genX d * (genY d ^ j.1 * (dx * constL (u ^ 2))) =
          (dx * (genY d ^ j.1 * genX d) +
            genX d * (yPowDer dy j.1 * genX d + genY d ^ j.1 * dx)) * constL (u ^ 2) := by
        simp only [add_mul, mul_add, mul_assoc]; abel
      rw [hrhs, ← add_mul]
      congr 1
      rw [hyx_pow, hyx_der]
      simp only [mul_add, ← mul_assoc, ← sq, hx2_rel]
      have hyp_ge : ∀ m : ℕ, d + 3 ≤ m → yPowDer dy m = 0 := fun m hm => by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [hyp_add (d + 3) q, hrym, hym_rel, zero_mul, zero_mul, add_zero]
      have hmain : yPowDer dy (d + 2) * genY d ^ j.1 + genY d ^ (d + 2) * yPowDer dy j.1 =
          if j.1 = 0 then yPowDer dy (d + 2) else 0 := by
        rw [← hyp_add (d + 2) j.1]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · rw [if_neg hj0, hyp_ge _ (by omega)]
      have hsplit : dx * genX d * genY d ^ j.1 +
          dx * (if j.1 % 2 = 1 then genY d ^ (j.1 + 1) else 0) +
          (genX d * dx * genY d ^ j.1 + genY d ^ (d + 2) * yPowDer dy j.1 +
            genX d * (if j.1 % 2 = 1 then yPowDer dy (j.1 + 1) else 0)) =
          ((dx * genX d + genX d * dx) * genY d ^ j.1 + genY d ^ (d + 2) * yPowDer dy j.1) +
          (if j.1 % 2 = 1 then dx * genY d ^ (j.1 + 1) + genX d * yPowDer dy (j.1 + 1) else 0) := by
        split_ifs <;> simp only [add_mul, mul_zero, mul_assoc, add_zero] <;> abel
      rw [hsplit, hx2_der, hmain]
  have hleib_X : ∀ a : FrobAlg d, f (a * genX d) = f a * genX d + a * f (genX d) := fun a => by
    rw [hf_X]
    conv_lhs => rw [decomp a]
    conv_rhs => rw [decomp a]
    simp only [Finset.sum_mul, map_sum, hleib_X_single, Finset.sum_add_distrib]
  have hleib : ∀ a b : FrobAlg d, f (a * b) = f a * b + a * f b := by
    have hcomp : ∀ b c : FrobAlg d,
        (∀ a, f (a * b) = f a * b + a * f b) → (∀ a, f (a * c) = f a * c + a * f c) →
        ∀ a, f (a * (b * c)) = f a * (b * c) + a * f (b * c) := by
      intro b c hb hc a
      rw [← mul_assoc, hc (a * b), hb a, hc b, add_mul, mul_add]
      simp only [mul_assoc]; abel
    have hpowY : ∀ (k : ℕ) (a : FrobAlg d),
        f (a * genY d ^ k) = f a * genY d ^ k + a * f (genY d ^ k) := fun k => by
      induction k with
      | zero =>
        intro a; rw [pow_zero, mul_one, mul_one, show (1 : FrobAlg d) = constL 1 from rfl,
          hf_constL, mul_zero, add_zero]
      | succ m ih => exact hcomp _ _ ih hleib_Y
    have hsingle_b : ∀ (i : Fin 2) (j : Fin (d + 3)) (u : GaloisField 2 d) (a : FrobAlg d),
        f (a * single i j u) = f a * single i j u + a * f (single i j u) := by
      intro i j u a
      rw [single_eq_gen]
      fin_cases i
      · rw [Fin.zero_eta, if_pos rfl, one_mul]
        exact hcomp (genY d ^ j.1) (constL u) (hpowY j.1) (fun x => hleib_L x u) a
      · rw [Fin.mk_one, if_neg one_ne_zero]
        exact hcomp (genX d * genY d ^ j.1) (constL u)
          (hcomp (genX d) (genY d ^ j.1) hleib_X (hpowY j.1)) (fun x => hleib_L x u) a
    intro a b
    conv_lhs => rw [decomp b]
    conv_rhs => rw [decomp b]
    simp only [Finset.mul_sum, map_sum, hsingle_b, Finset.sum_add_distrib]
  exact ⟨⟨⟨f, hleib⟩, hf_constL⟩, hf_X, hf_Y⟩

private lemma der_to_isValidBimodPair {d : ℕ} [NeZero d] (D : bimodDerivations d) :
    IsValidBimodPair (D.1.1 (genX d))
      (D.1.1 (genY d)) := by
  obtain ⟨hxL, hyL, hyx_rel, hx2_rel, hym_rel⟩ := defining_relations d
  set f : FrobAlg d →ₗ[ZMod 2] FrobAlg d := D.1.1
  have hleib : ∀ a b : FrobAlg d, f (a * b) = f a * b + a * f b := D.1.2
  have hpow : ∀ k : ℕ, f (genY d ^ k) = yPowDer (f (genY d)) k := derivation_genY_pow D.1
  have hL : ∀ u, f (constL u) = 0 := D.2
  have hwt : ∀ g : FrobAlg d, (∀ u, constL u * g = g * constL (u ^ 2)) →
      ∀ u, constL u * f g = f g * constL (u ^ 2) := fun g hg u => by
    have := congrArg f (hg u)
    rw [hleib, hleib, hL, hL, zero_mul, mul_zero, zero_add, add_zero] at this
    exact this
  refine ⟨hwt _ hxL, hwt _ hyL, ?_, ?_, ?_⟩
  · have h := congrArg f hx2_rel
    rw [sq, hleib, hpow (d + 2)] at h
    rw [← h, add_self]
  · have h := congrArg f hyx_rel
    rw [hleib, map_add, hleib, hpow 2] at h
    calc f (genY d) * genX d + genY d * f (genX d) + f (genX d) * genY d +
          genX d * f (genY d) + yPowDer (f (genY d)) 2
        = (f (genY d) * genX d + genY d * f (genX d)) +
            ((f (genX d) * genY d + genX d * f (genY d)) + yPowDer (f (genY d)) 2) := by abel
      _ = 0 := by rw [h, add_self]
  · have h := congrArg f hym_rel
    rw [hpow (d + 3), map_zero] at h
    exact h

private lemma bimodDer_injective {d : ℕ} [NeZero d] {D₁ D₂ : bimodDerivations d}
    (hx : D₁.1.1 (genX d) = D₂.1.1 (genX d))
    (hy : D₁.1.1 (genY d) = D₂.1.1 (genY d)) : D₁ = D₂ := by
  have hsub : ∀ a : FrobAlg d, (D₁ - D₂).1.1 a = 0 := by
    set E := D₁ - D₂
    have hL : ∀ u, E.1.1 (constL u) = 0 := E.2
    have hX : E.1.1 (genX d) = 0 := sub_eq_zero.mpr hx
    have hY : E.1.1 (genY d) = 0 := sub_eq_zero.mpr hy
    have hmul : ∀ b c : FrobAlg d, E.1.1 b = 0 → E.1.1 c = 0 → E.1.1 (b * c) = 0 :=
      fun b c hb hc => by rw [E.1.2, hb, hc, zero_mul, mul_zero, add_zero]
    have hpowY : ∀ k : ℕ, E.1.1 (genY d ^ k) = 0 := fun k => by
      induction k with
      | zero => exact hL 1
      | succ m ih => rw [pow_succ]; exact hmul _ _ ih hY
    intro a
    rw [decomp a, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [single_eq_gen]
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, one_mul]
      exact hmul _ _ (hpowY j.1) (hL _)
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact hmul _ _ (hmul _ _ hX (hpowY j.1)) (hL _)
  exact sub_eq_zero.mp (Subtype.ext (Subtype.ext (LinearMap.ext hsub)))

private lemma card_bimodDer_eq_validPairs {d : ℕ} [NeZero d] :
    Nat.card (bimodDerivations d) =
      Nat.card {p : FrobAlg d × FrobAlg d // IsValidBimodPair p.1 p.2} := by
  refine Nat.card_congr
    { toFun := fun D => ⟨⟨D.1.1 (genX d),
        D.1.1 (genY d)⟩, der_to_isValidBimodPair D⟩
      invFun := fun ⟨⟨dx, dy⟩, hv⟩ => (isValidBimodPair_to_der hv).choose
      left_inv := fun D => by
        have hs := (isValidBimodPair_to_der (der_to_isValidBimodPair D)).choose_spec
        exact bimodDer_injective hs.1 hs.2
      right_inv := fun ⟨⟨dx, dy⟩, hv⟩ => by
        have hs := (isValidBimodPair_to_der hv).choose_spec
        apply Subtype.ext; exact Prod.ext hs.1 hs.2 }

private lemma weight1_decomp_ge3 {d : ℕ} [NeZero d] (hd : 3 ≤ d) {a : FrobAlg d}
    (ha : ∀ u : GaloisField 2 d, constL u * a = a * constL (u ^ 2)) :
    a = single 1 0 (a 1 0) + single 0 1 (a 0 1) +
      single 0 ⟨d + 1, by omega⟩ (a 0 ⟨d + 1, by omega⟩) +
      single 1 ⟨d, by omega⟩ (a 1 ⟨d, by omega⟩) := by
  have ha' : ∀ i j, (i.1 + j.1) % d ≠ 1 → a i j = 0 := by
    have := (weight_iff a 1).mp (by simpa [frobPow_one] using ha)
    simpa [Nat.mod_eq_of_lt (by omega : 1 < d)] using this
  ext i j
  fin_cases i
  · by_cases h1 : j.1 = 1
    · have hj1 : j = 1 := Fin.ext h1
      rw [hj1]; simp [single, Fin.ext_iff, show d ≠ 0 by omega]
    · by_cases h2 : j.1 = d + 1
      · have hj2 : j = ⟨d + 1, by omega⟩ := Fin.ext h2
        rw [hj2]; simp [single, Fin.ext_iff, show d ≠ 0 by omega]
      · have hmod : (0 + j.1) % d ≠ 1 := by
          rw [zero_add]; intro hm
          have hdiv := (Nat.div_add_mod j.1 d).symm
          rw [hm] at hdiv
          have hj2 := j.2
          set q := j.1 / d
          rcases q with _ | _ | q'
          · omega
          · omega
          · have : d * (q' + 1 + 1) ≥ 2 * d := by
              calc d * (q' + 1 + 1) = d * q' + 2 * d := by ring
                _ ≥ 2 * d := Nat.le_add_left _ _
            omega
        have hn1 : j ≠ 1 := fun he => h1 (congrArg Fin.val he)
        have hn2 : j ≠ ⟨d + 1, by omega⟩ := fun he => h2 (congrArg Fin.val he)
        simp [ha' 0 j hmod, single, hn1, hn2]
  · by_cases h1 : j.1 = 0
    · have hj1 : j = 0 := Fin.ext h1
      rw [hj1]; simp [single, Fin.ext_iff, show (0 : ℕ) ≠ d by omega]
    · by_cases h2 : j.1 = d
      · have hj2 : j = ⟨d, by omega⟩ := Fin.ext h2
        rw [hj2]; simp [single, Fin.ext_iff, show d ≠ 0 by omega]
      · have hmod : (1 + j.1) % d ≠ 1 := by
          intro hm
          have hdiv := (Nat.div_add_mod (1 + j.1) d).symm
          rw [hm] at hdiv
          have hj2 := j.2
          set q := (1 + j.1) / d
          rcases q with _ | _ | q'
          · omega
          · omega
          · have : d * (q' + 1 + 1) ≥ 2 * d := by
              calc d * (q' + 1 + 1) = d * q' + 2 * d := by ring
                _ ≥ 2 * d := Nat.le_add_left _ _
            omega
        have hn1 : j ≠ 0 := fun he => h1 (congrArg Fin.val he)
        have hn2 : j ≠ ⟨d, by omega⟩ := fun he => h2 (congrArg Fin.val he)
        simp [ha' 1 j hmod, single, hn1, hn2]

private lemma yPowDer_add {d : ℕ} [NeZero d] (a b : FrobAlg d) (k : ℕ) :
    yPowDer (a + b) k = yPowDer a k + yPowDer b k := by
  induction k with
  | zero => simp [yPowDer]
  | succ m ih =>
    simp only [yPowDer, ih, add_mul, mul_add]; abel

private lemma yPowDer_single0 {d : ℕ} [NeZero d] (j : Fin (d + 3)) (u : GaloisField 2 d)
    (k : ℕ) :
    yPowDer (single 0 j u) k =
      if k = 0 then 0
      else trunc 0 (j.1 + k - 1) (∑ s ∈ Finset.range k, frobPow u (k - 1 - s)) := by
  split_ifs with hk
  · subst hk; simp [yPowDer]
  · rw [yPowDer_eq_sum]
    have hterm : ∀ s ∈ Finset.range k,
        genY d ^ s * single 0 j u * genY d ^ (k - 1 - s) =
          trunc 0 (j.1 + k - 1) (frobPow u (k - 1 - s)) := by
      intro s hs
      have hlt : s < k := Finset.mem_range.mp hs
      rw [genY_pow, genY_pow]
      change mulDef (mulDef (trunc 0 s 1) (single 0 j u)) (trunc 0 (k - 1 - s) 1) = _
      rw [mulDef_trunc_left, if_pos rfl, frobPow_map_one, one_mul]
      by_cases hsj : s + j.1 < d + 3
      · rw [trunc, dif_pos hsj, mulDef_trunc_right, if_pos rfl, mul_one,
          show s + j.1 + (k - 1 - s) = j.1 + k - 1 by omega]
      · rw [trunc_of_ge 0 (by omega), mulDef_zero_left, trunc_of_ge 0 (by omega)]
    rw [Finset.sum_congr rfl hterm]
    have htr_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → GaloisField 2 d),
        (∑ t ∈ S, trunc (d := d) 0 (j.1 + k - 1) (g t)) =
          trunc 0 (j.1 + k - 1) (∑ t ∈ S, g t) := fun S g => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert t S hts ih => simp [hts, trunc_add, ih]
    exact htr_sum _ _

private lemma yPowDer_single1 {d : ℕ} [NeZero d] (j : Fin (d + 3)) (u : GaloisField 2 d)
    {k : ℕ} (hk : 1 ≤ k) :
    yPowDer (single 1 j u) k =
      trunc 1 (j.1 + k - 1) (∑ s ∈ Finset.range k, frobPow u (k - 1 - s)) +
      trunc 0 (j.1 + k)
        (∑ s ∈ (Finset.range k).filter (fun s => s % 2 = 1), frobPow u (k - 1 - s)) := by
  rw [yPowDer_eq_sum]
  have hterm : ∀ s ∈ Finset.range k,
      genY d ^ s * single 1 j u * genY d ^ (k - 1 - s) =
        trunc 1 (j.1 + k - 1) (frobPow u (k - 1 - s)) +
        (if s % 2 = 1 then trunc 0 (j.1 + k) (frobPow u (k - 1 - s)) else 0) := by
    intro s hs
    have hlt : s < k := Finset.mem_range.mp hs
    rw [genY_pow, genY_pow]
    change mulDef (mulDef (trunc 0 s 1) (single 1 j u)) (trunc 0 (k - 1 - s) 1) = _
    rw [mulDef_trunc_left, if_neg one_ne_zero]
    dsimp only
    rw [if_pos rfl, frobPow_map_one, one_mul, mulDef_add_left]
    have htr_tr : ∀ (i : Fin 2) (m n : ℕ) (v : GaloisField 2 d),
        mulDef (trunc i m v) (trunc 0 n 1) = trunc i (m + n) (frobPow v n) := by
      intro i m n v
      by_cases hm : m < d + 3
      · rw [trunc, dif_pos hm, mulDef_trunc_right, if_pos rfl, mul_one]
      · rw [trunc_of_ge i (by omega), mulDef_zero_left, trunc_of_ge i (by omega)]
    rw [htr_tr, show s + j.1 + (k - 1 - s) = j.1 + k - 1 by omega]
    split_ifs with hp
    · rw [htr_tr, show s + j.1 + 1 + (k - 1 - s) = j.1 + k by omega]
    · rw [mulDef_zero_left]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have htr_sum : ∀ (i : Fin 2) (m : ℕ) {ι : Type} (S : Finset ι) (g : ι → GaloisField 2 d),
      (∑ t ∈ S, trunc (d := d) i m (g t)) = trunc i m (∑ t ∈ S, g t) := by
    intro i m ι S g
    induction S using Finset.cons_induction with
    | empty => simp
    | cons t S hts ih => simp [Finset.sum_cons, trunc_add, ih]
  rw [htr_sum, ← Finset.sum_filter, htr_sum]

private lemma finrank_bimodDer_ge3 {d : ℕ} [hd : NeZero d] (hd3 : 3 ≤ d) :
    Module.finrank (ZMod 2) (bimodDerivations d) =
      (if 2 ∣ d then 3 * d else 3 * d - 1) + (if 3 ∣ d then 2 else 0) := by
  have hd0 : d ≠ 0 := hd.out
  let L := GaloisField 2 d
  have hcard_finrank : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] {n : ℕ},
      Nat.card V = 2 ^ n → Module.finrank (ZMod 2) V = n := by
    intro V _ _ _ n h
    have hm := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [h, Nat.card_eq_fintype_card, ZMod.card 2] at hm
    exact Nat.pow_right_injective (by omega) hm.symm
  have hcardL : Nat.card L = 2 ^ d := GaloisField.card 2 d hd0
  have hcardW3 : Nat.card (f8TraceKer d) = 2 ^ (if 3 ∣ d then 2 else 0) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2,
      finrank_f8TraceKer hd0]
  let mkVec : L → L → L → L → FrobAlg d := fun c1 c2 c3 c4 =>
    single 1 0 c1 + single 0 1 c2 + single 0 ⟨d + 1, by omega⟩ c3 + single 1 ⟨d, by omega⟩ c4
  have hmk_wt : ∀ c1 c2 c3 c4, ∀ u : L,
      constL u * mkVec c1 c2 c3 c4 = mkVec c1 c2 c3 c4 * constL (u ^ 2) := by
    intro c1 c2 c3 c4
    rw [show (∀ u, constL u * mkVec c1 c2 c3 c4 = mkVec c1 c2 c3 c4 * constL (u ^ 2)) ↔
      ∀ u, constL u * mkVec c1 c2 c3 c4 = mkVec c1 c2 c3 c4 * constL (frobPow u 1) by
      simp [frobPow_one], weight_iff]
    intro i j hij
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at hij
    have h1 : ¬ (i = 1 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩; simp [Nat.mod_eq_of_lt (by omega : 1 < d)] at hij
    have h2 : ¬ (i = 0 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩; simp [Nat.mod_eq_of_lt (by omega : 1 < d)] at hij
    have h3 : ¬ (i = 0 ∧ j = ⟨d + 1, by omega⟩) := by
      rintro ⟨rfl, rfl⟩
      simp [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < d)] at hij
    have h4 : ¬ (i = 1 ∧ j = ⟨d, by omega⟩) := by
      rintro ⟨rfl, rfl⟩
      simp [show 1 + d = d + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 1 < d)] at hij
    simp [mkVec, single, h1, h2, h3, h4]
  have hrx2 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : L,
      mkVec a1 a2 a3 a4 * genX d + genX d * mkVec a1 a2 a3 a4 +
        yPowDer (mkVec b1 b2 b3 b4) (d + 2) =
      single 1 1 (a2 + a2 ^ 2) + single 0 2 (a2 ^ 2) +
      single 1 ⟨d + 1, by omega⟩
        (a3 + a3 ^ 2 + (if d % 2 = 1 then a4 ^ 2 else 0) + (b1 ^ 4 + tailFrobSum d b1)) +
      single 0 ⟨d + 2, by omega⟩
        ((a1 + a1 ^ 2) + (if d % 2 = 1 then 0 else a3 ^ 2) + (b2 ^ 4 + tailFrobSum d b2) +
          (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
            frobPow b1 (d + 1 - s))) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4
    have hdx : mkVec a1 a2 a3 a4 * genX d + genX d * mkVec a1 a2 a3 a4 =
        single 0 ⟨d + 2, by omega⟩ (a1 + a1 ^ 2) +
        (single 1 1 (a2 + a2 ^ 2) + single 0 2 (a2 ^ 2)) +
        (single 1 ⟨d + 1, by omega⟩ (a3 + a3 ^ 2) +
          single 0 ⟨d + 2, by omega⟩ (if d % 2 = 1 then 0 else a3 ^ 2)) +
        single 1 ⟨d + 1, by omega⟩ (if d % 2 = 1 then a4 ^ 2 else 0) := by
      calc mkVec a1 a2 a3 a4 * genX d + genX d * mkVec a1 a2 a3 a4
          = (single 1 0 a1 * genX d + genX d * single 1 0 a1) +
            (single 0 1 a2 * genX d + genX d * single 0 1 a2) +
            (single 0 ⟨d + 1, by omega⟩ a3 * genX d + genX d * single 0 ⟨d + 1, by omega⟩ a3) +
            (single 1 ⟨d, by omega⟩ a4 * genX d + genX d * single 1 ⟨d, by omega⟩ a4) := by
            simp only [mkVec, add_mul, mul_add]; abel
        _ = _ := by
            simp only [comm_single_genX, Fin.isValue, one_ne_zero,
              Fin.val_zero, Fin.val_one, ↓reduceIte, show (0 : ℕ) % 2 ≠ 1 by omega, add_zero,
              show (1 : ℕ) % 2 = 1 from rfl, show d ≠ 0 by omega, zero_add]
            have ht1 : trunc (d := d) 0 (d + 2) (a1 + a1 ^ 2) =
                single 0 ⟨d + 2, by omega⟩ (a1 + a1 ^ 2) := dif_pos (by omega)
            have ht2 : trunc (d := d) 0 2 (a2 ^ 2) = single 0 2 (a2 ^ 2) := dif_pos (by omega)
            have ht3 : (if (d + 1) % 2 = 1 then trunc (d := d) 0 (d + 1 + 1) (a3 ^ 2) else 0) =
                single 0 ⟨d + 2, by omega⟩ (if d % 2 = 1 then 0 else a3 ^ 2) := by
              by_cases hp : d % 2 = 1
              · have hp1 : (d + 1) % 2 ≠ 1 := by omega
                simp [hp, hp1]
              · have hp1 : (d + 1) % 2 = 1 := by omega
                simp [hp, hp1, trunc, show d + 1 + 1 < d + 3 by omega]
            have ht4 : (if d % 2 = 1 then trunc (d := d) 1 (d + 1) (a4 ^ 2) else 0) =
                single 1 ⟨d + 1, by omega⟩ (if d % 2 = 1 then a4 ^ 2 else 0) := by
              split_ifs <;> simp [trunc, show d + 1 < d + 3 by omega]
            rw [ht1, ht2, ht3, ht4]
    have hdy : yPowDer (mkVec b1 b2 b3 b4) (d + 2) =
        single 1 ⟨d + 1, by omega⟩ (b1 ^ 4 + tailFrobSum d b1) +
        single 0 ⟨d + 2, by omega⟩
          (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1), frobPow b1 (d + 1 - s)) +
        single 0 ⟨d + 2, by omega⟩ (b2 ^ 4 + tailFrobSum d b2) := by
      simp only [mkVec, yPowDer_add, yPowDer_single1 _ _ (by omega : 1 ≤ d + 2),
        yPowDer_single0, show d + 2 ≠ 0 by omega, ↓reduceIte,
        show d + 2 - 1 = d + 1 by omega, sum_frobPow_d_add_2 hd3,
        trunc_of_ge 0 (by omega : d + 3 ≤ d + 1 + (d + 2) - 1),
        trunc_of_ge 1 (by omega : d + 3 ≤ d + (d + 2) - 1),
        trunc_of_ge 0 (by omega : d + 3 ≤ d + (d + 2)), add_zero]
      simp only [Fin.val_zero, Fin.val_one, zero_add, show d + 2 - 1 = d + 1 by omega,
        show 1 + (d + 2) - 1 = d + 2 by omega]
      rw [show trunc (d := d) 1 (d + 1) _ = single 1 ⟨d + 1, by omega⟩ _ from dif_pos (by omega),
        show trunc (d := d) 0 (d + 2) _ = single 0 ⟨d + 2, by omega⟩ _ from dif_pos (by omega),
        show trunc (d := d) 0 (d + 2) _ = single 0 ⟨d + 2, by omega⟩ _ from dif_pos (by omega)]
    rw [hdx, hdy]
    have hv2 : ((2 : Fin (d + 3)) : ℕ) = 2 := by
      change 2 % (d + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
    have h1ne : (1 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := fun h => by
      have h1 : 1 % (d + 3) = d + 1 := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega : 1 < d + 3)] at h1
      omega
    have h2ne : (2 : Fin (d + 3)) ≠ ⟨d + 2, by omega⟩ := fun h => by
      have h2 : 2 = d + 2 := hv2.symm.trans (congrArg Fin.val h)
      omega
    ext i j; simp only [add_apply, single_apply]
    by_cases h1 : i = 1 ∧ j = 1
    · rcases h1 with ⟨rfl, rfl⟩; simp [h1ne]
    · by_cases h2 : i = 0 ∧ j = 2
      · rcases h2 with ⟨rfl, rfl⟩; simp [h2ne]
      · by_cases h3 : i = 1 ∧ j = ⟨d + 1, by omega⟩
        · rcases h3 with ⟨rfl, rfl⟩; simp [h1ne.symm]
        · by_cases h4 : i = 0 ∧ j = ⟨d + 2, by omega⟩
          · rcases h4 with ⟨rfl, rfl⟩; simp [h2ne.symm]; abel
          · simp [h1, h2, h3, h4]
  have hrym : ∀ b1 b2 b3 b4 : L,
      yPowDer (mkVec b1 b2 b3 b4) (d + 3) =
        single 1 ⟨d + 2, by omega⟩ (tailFrobSum d b1) := by
    intro b1 b2 b3 b4
    simp only [mkVec, yPowDer_add, yPowDer_single1 _ _ (by omega : 1 ≤ d + 3),
      yPowDer_single0, show d + 3 ≠ 0 by omega, ↓reduceIte,
      show d + 3 - 1 = d + 2 by omega, sum_frobPow_d_add_3 hd3, Fin.val_zero, Fin.val_one,
      zero_add, show 1 + (d + 3) - 1 = d + 3 by omega,
      trunc_of_ge 0 (le_refl (d + 3)),
      trunc_of_ge 0 (by omega : d + 3 ≤ d + 1 + (d + 3) - 1),
      trunc_of_ge 1 (by omega : d + 3 ≤ d + (d + 3) - 1),
      trunc_of_ge 0 (by omega : d + 3 ≤ d + (d + 3)), add_zero]
    exact dif_pos (by omega)
  have hryx : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : L,
      mkVec b1 b2 b3 b4 * genX d + genY d * mkVec a1 a2 a3 a4 +
        mkVec a1 a2 a3 a4 * genY d + genX d * mkVec b1 b2 b3 b4 +
        yPowDer (mkVec b1 b2 b3 b4) 2 =
      single 1 1 ((a1 + b1 + b2) + (a1 + b1 + b2) ^ 2) +
      single 0 2 (a1 + b1 + b2 + (a2 + a2 ^ 2)) +
      single 1 ⟨d + 1, by omega⟩
        (a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4 + (if d % 2 = 1 then 0 else b4 ^ 2)) +
      single 0 ⟨d + 2, by omega⟩
        ((a3 + a3 ^ 2) + a4 + (b1 + b1 ^ 2) +
          b3 + (if d % 2 = 1 then b3 ^ 2 else 0) + b4) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4
    have hv2 : ((2 : Fin (d + 3)) : ℕ) = 2 := by
      change 2 % (d + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
    have hj2 : (⟨1 + 1, by omega⟩ : Fin (d + 3)) = 2 := Fin.ext hv2.symm
    have h1ne : (1 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := fun h => by
      have h1 : 1 % (d + 3) = d + 1 := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega : 1 < d + 3)] at h1
      omega
    have h2ne : (2 : Fin (d + 3)) ≠ ⟨d + 2, by omega⟩ := fun h => by
      have h2 : 2 = d + 2 := hv2.symm.trans (congrArg Fin.val h)
      omega
    have htr : ∀ (i : Fin 2) (k : ℕ) (h : k < d + 3) (v : L),
        trunc (d := d) i k v = single i ⟨k, h⟩ v := fun i k h v => dif_pos h
    have hcommY : ∀ c1 c2 c3 c4 : L,
        mkVec c1 c2 c3 c4 * genY d + genY d * mkVec c1 c2 c3 c4 =
          single 1 1 (c1 + c1 ^ 2) + single 0 2 (c1 + c2 + c2 ^ 2) +
          single 0 ⟨d + 2, by omega⟩ (c3 + c3 ^ 2 + c4) +
          single 1 ⟨d + 1, by omega⟩ (c4 + c4 ^ 2) := fun c1 c2 c3 c4 => by
      calc mkVec c1 c2 c3 c4 * genY d + genY d * mkVec c1 c2 c3 c4
          = (single 1 0 c1 * genY d + genY d * single 1 0 c1) +
            (single 0 1 c2 * genY d + genY d * single 0 1 c2) +
            (single 0 ⟨d + 1, by omega⟩ c3 * genY d + genY d * single 0 ⟨d + 1, by omega⟩ c3) +
            (single 1 ⟨d, by omega⟩ c4 * genY d + genY d * single 1 ⟨d, by omega⟩ c4) := by
            simp only [mkVec, mul_add, add_mul]; abel
        _ = _ := by
            simp only [comm_single_genY, Fin.isValue, ↓reduceIte, zero_ne_one, add_zero,
              Fin.val_zero, Fin.val_one, zero_add]
            rw [htr 1 1 (by omega), htr 0 2 (by omega), htr 0 (1 + 1) (by omega),
              htr 0 (d + 1 + 1) (by omega), htr 1 (d + 1) (by omega), htr 0 (d + 2) (by omega)]
            simp only [hj2,
              show (⟨d + 1 + 1, by omega⟩ : Fin (d + 3)) = ⟨d + 2, by omega⟩ from rfl]
            ext i j; simp only [add_apply, single_apply]
            by_cases e1 : i = 1 ∧ j = 1
            · rcases e1 with ⟨rfl, rfl⟩; simp [h1ne]
            · by_cases e2 : i = 0 ∧ j = 2
              · rcases e2 with ⟨rfl, rfl⟩; simp [h2ne]; abel
              · by_cases e3 : i = 0 ∧ j = ⟨d + 2, by omega⟩
                · rcases e3 with ⟨rfl, rfl⟩; simp [h2ne.symm]
                · by_cases e4 : i = 1 ∧ j = ⟨d + 1, by omega⟩
                  · rcases e4 with ⟨rfl, rfl⟩; simp [h1ne.symm]
                  · simp [e1, e2, e3, e4]
    have hcommX : mkVec b1 b2 b3 b4 * genX d + genX d * mkVec b1 b2 b3 b4 =
        single 0 ⟨d + 2, by omega⟩ (b1 + b1 ^ 2 + (if d % 2 = 1 then 0 else b3 ^ 2)) +
        single 1 1 (b2 + b2 ^ 2) + single 0 2 (b2 ^ 2) +
        single 1 ⟨d + 1, by omega⟩ (b3 + b3 ^ 2 + (if d % 2 = 1 then b4 ^ 2 else 0)) := by
      calc mkVec b1 b2 b3 b4 * genX d + genX d * mkVec b1 b2 b3 b4
          = (single 1 0 b1 * genX d + genX d * single 1 0 b1) +
            (single 0 1 b2 * genX d + genX d * single 0 1 b2) +
            (single 0 ⟨d + 1, by omega⟩ b3 * genX d + genX d * single 0 ⟨d + 1, by omega⟩ b3) +
            (single 1 ⟨d, by omega⟩ b4 * genX d + genX d * single 1 ⟨d, by omega⟩ b4) := by
            simp only [mkVec, add_mul, mul_add]; abel
        _ = _ := by
            simp only [comm_single_genX, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.val_zero,
              Fin.val_one, show (0 : ℕ) % 2 ≠ 1 by omega, add_zero, show (1 : ℕ) % 2 = 1 from rfl,
              hd0, zero_add]
            rw [htr 0 (d + 2) (by omega), htr 0 (1 + 1) (by omega)]
            simp only [hj2]
            have hc3 : (if (d + 1) % 2 = 1 then trunc (d := d) 0 (d + 1 + 1) (b3 ^ 2) else 0) =
                single 0 ⟨d + 2, by omega⟩ (if d % 2 = 1 then 0 else b3 ^ 2) := by
              by_cases hp : d % 2 = 1
              · simp [hp, show (d + 1) % 2 ≠ 1 by omega]
              · simp [hp, show (d + 1) % 2 = 1 by omega, htr 0 (d + 1 + 1) (by omega)]
            have hc4 : (if d % 2 = 1 then trunc (d := d) 1 (d + 1) (b4 ^ 2) else 0) =
                single 1 ⟨d + 1, by omega⟩ (if d % 2 = 1 then b4 ^ 2 else 0) := by
              split_ifs <;> simp [htr 1 (d + 1) (by omega)]
            rw [hc3, hc4]
            ext i j; simp only [add_apply, single_apply]
            by_cases e1 : i = 0 ∧ j = ⟨d + 2, by omega⟩
            · rcases e1 with ⟨rfl, rfl⟩; simp [h2ne.symm]
            · by_cases e2 : i = 1 ∧ j = 1
              · rcases e2 with ⟨rfl, rfl⟩; simp [h1ne]
              · by_cases e3 : i = 0 ∧ j = 2
                · rcases e3 with ⟨rfl, rfl⟩; simp [h2ne]
                · by_cases e4 : i = 1 ∧ j = ⟨d + 1, by omega⟩
                  · rcases e4 with ⟨rfl, rfl⟩; simp [h1ne.symm]
                  · simp [e1, e2, e3, e4]
    have hrearr : mkVec b1 b2 b3 b4 * genX d + genY d * mkVec a1 a2 a3 a4 +
        mkVec a1 a2 a3 a4 * genY d + genX d * mkVec b1 b2 b3 b4 +
        yPowDer (mkVec b1 b2 b3 b4) 2 =
        (mkVec a1 a2 a3 a4 * genY d + genY d * mkVec a1 a2 a3 a4) +
        (mkVec b1 b2 b3 b4 * genX d + genX d * mkVec b1 b2 b3 b4) +
        (mkVec b1 b2 b3 b4 * genY d + genY d * mkVec b1 b2 b3 b4) := by
      simp only [yPowDer, pow_zero, one_mul, zero_mul, zero_add, pow_one]; abel
    rw [hrearr, hcommY a1 a2 a3 a4, hcommX, hcommY b1 b2 b3 b4]
    have hsq3 : (a1 + b1 + b2) ^ 2 = a1 ^ 2 + b1 ^ 2 + b2 ^ 2 := by
      rw [add_pow_char, add_pow_char]
    rw [hsq3]
    have hcancel : ∀ x : L, x + x = 0 := gf2_add_self
    by_cases hp : d % 2 = 1 <;> simp only [hp, ↓reduceIte, add_zero]
    · ext i j; simp only [add_apply, single_apply]
      by_cases hA : i = 1 ∧ j = 1
      · rcases hA with ⟨rfl, rfl⟩; simp [h1ne]; abel
      · by_cases hB : i = 0 ∧ j = 2
        · rcases hB with ⟨rfl, rfl⟩
          simp only [Fin.isValue, zero_ne_one, false_and, ↓reduceIte,
            true_and, h2ne, add_zero, zero_add]
          calc a1 + a2 + a2 ^ 2 + b2 ^ 2 + (b1 + b2 + b2 ^ 2)
              = (b2 ^ 2 + b2 ^ 2) + (a1 + b1 + b2 + (a2 + a2 ^ 2)) := by abel
            _ = _ := by rw [hcancel, zero_add]
        · by_cases hC : i = 1 ∧ j = ⟨d + 1, by omega⟩
          · rcases hC with ⟨rfl, rfl⟩
            simp only [Fin.isValue, true_and, h1ne.symm, ↓reduceIte,
              one_ne_zero, false_and, add_zero, zero_add]
            calc a4 + a4 ^ 2 + (b3 + b3 ^ 2 + b4 ^ 2) + (b4 + b4 ^ 2)
                = (b4 ^ 2 + b4 ^ 2) + (a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4) := by abel
              _ = _ := by rw [hcancel, zero_add]
          · by_cases hD : i = 0 ∧ j = ⟨d + 2, by omega⟩
            · rcases hD with ⟨rfl, rfl⟩; simp [h2ne.symm]; abel
            · simp [hA, hB, hC, hD]
    · ext i j; simp only [add_apply, single_apply]
      by_cases hA : i = 1 ∧ j = 1
      · rcases hA with ⟨rfl, rfl⟩; simp [h1ne]; abel
      · by_cases hB : i = 0 ∧ j = 2
        · rcases hB with ⟨rfl, rfl⟩
          simp only [Fin.isValue, zero_ne_one, false_and, ↓reduceIte,
            true_and, h2ne, add_zero, zero_add]
          calc a1 + a2 + a2 ^ 2 + b2 ^ 2 + (b1 + b2 + b2 ^ 2)
              = (b2 ^ 2 + b2 ^ 2) + (a1 + b1 + b2 + (a2 + a2 ^ 2)) := by abel
            _ = _ := by rw [hcancel, zero_add]
        · by_cases hC : i = 1 ∧ j = ⟨d + 1, by omega⟩
          · rcases hC with ⟨rfl, rfl⟩; simp [h1ne.symm]; abel
          · by_cases hD : i = 0 ∧ j = ⟨d + 2, by omega⟩
            · rcases hD with ⟨rfl, rfl⟩
              simp only [Fin.isValue, zero_ne_one, false_and,
                ↓reduceIte, true_and, h2ne.symm, add_zero, zero_add]
              calc a3 + a3 ^ 2 + a4 + (b1 + b1 ^ 2 + b3 ^ 2) + (b3 + b3 ^ 2 + b4)
                  = (b3 ^ 2 + b3 ^ 2) + (a3 + a3 ^ 2 + a4 + (b1 + b1 ^ 2) + b3 + b4) := by abel
                _ = _ := by rw [hcancel, zero_add]
            · simp [hA, hB, hC, hD]
  have h4zero : ∀ x1 x2 x3 x4 : L,
      single (d := d) 1 1 x1 + single 0 2 x2 + single 1 ⟨d + 1, by omega⟩ x3 +
        single 0 ⟨d + 2, by omega⟩ x4 = 0 ↔
      x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
    have hv2 : ((2 : Fin (d + 3)) : ℕ) = 2 := by
      change 2 % (d + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
    have h1ne : (1 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := fun h => by
      have h1 : 1 % (d + 3) = d + 1 := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega : 1 < d + 3)] at h1
      omega
    have h2ne : (2 : Fin (d + 3)) ≠ ⟨d + 2, by omega⟩ := fun h => by
      have h2 : 2 = d + 2 := hv2.symm.trans (congrArg Fin.val h)
      omega
    intro x1 x2 x3 x4
    constructor
    · intro h
      have e1 : x1 = 0 := by simpa [single, h1ne] using congrFun (congrFun h 1) 1
      have e2 : x2 = 0 := by simpa [single, h2ne] using congrFun (congrFun h 0) 2
      have e3 : x3 = 0 := by
        simpa [single, h1ne.symm] using congrFun (congrFun h 1) ⟨d + 1, by omega⟩
      have e4 : x4 = 0 := by
        simpa [single, h2ne.symm] using congrFun (congrFun h 0) ⟨d + 2, by omega⟩
      exact ⟨e1, e2, e3, e4⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩; simp
  have heq0 : ∀ x y : L, x + y = 0 ↔ x = y := fun x y => by
    constructor <;> intro h
    · calc x = x + y + y := by rw [add_assoc, gf2_add_self, add_zero]
        _ = y := by rw [h, zero_add]
    · rw [h, gf2_add_self]
  have : Finite (bimodDerivations d) := Finite.of_injective
    (fun D : bimodDerivations d => (D.1.1 : FrobAlg d → FrobAlg d))
    (fun _ _ h => Subtype.ext (Subtype.ext (DFunLike.ext' h)))
  apply hcard_finrank
  rw [card_bimodDer_eq_validPairs]
  by_cases h2d : 2 ∣ d <;> simp only [h2d, ↓reduceIte]
  · have hnot_odd : d % 2 ≠ 1 := by omega
    have heven : Even d := even_iff_two_dvd.mpr h2d
    have hd4 : 4 ≤ d := by omega
    let eqv : {p : FrobAlg d × FrobAlg d // IsValidBimodPair p.1 p.2} ≃
        L × L × L × f8TraceKer d :=
      { toFun := fun ⟨⟨dx, dy⟩, hv⟩ =>
          ⟨dx 1 0, dx 1 ⟨d, by omega⟩, dy 0 ⟨d + 1, by omega⟩, ⟨dy 1 0, by
            have hdecY := weight1_decomp_ge3 hd3 hv.2.1
            have hm := hv.2.2.2.2
            rw [hdecY, hrym] at hm
            have hs : tailFrobSum d (dy 1 0) = 0 := by
              have := congrFun (congrFun hm 1) ⟨d + 2, by omega⟩
              simpa [single] using this
            exact (tailFrobSum_eq_zero_of_even_iff hd4 heven _).mp hs⟩⟩
        invFun := fun ⟨a1, a4, b3, ⟨b1, hb1⟩⟩ =>
          let a3 : L := b1 + frobTrace d a1
          let b2 : L := a1 + b1
          let b4 : L := a4 + b3
          ⟨⟨mkVec a1 0 a3 a4, mkVec b1 b2 b3 b4⟩, hmk_wt _ _ _ _, hmk_wt _ _ _ _, (by
            rw [hrx2, h4zero]
            have hs1 : tailFrobSum d b1 = 0 := tailFrobSum_eq_zero_of_mem_f8TraceKer hd3 hb1
            have htr_sq : (frobTrace d a1) ^ 2 = frobTrace d a1 := frobTrace_sq hd0 a1
            have ha3_as : a3 + a3 ^ 2 = b1 ^ 4 := by
              dsimp only [a3]
              rw [add_pow_char, htr_sq]
              have h0 : b1 + b1 ^ 2 + b1 ^ 4 = 0 := hb1
              calc b1 + frobTrace d a1 + (b1 ^ 2 + frobTrace d a1)
                  = (frobTrace d a1 + frobTrace d a1) + (b1 + b1 ^ 2) := by abel
                _ = b1 ^ 4 := by
                    rw [gf2_add_self, zero_add]; exact (heq0 _ _).mp (by rwa [add_assoc] at h0)
            have hodd_b1 := oddFrobSum_f8TraceKer hd3 hb1
            rw [if_pos heven] at hodd_b1
            refine ⟨by simp, by simp, ?_, ?_⟩
            · rw [if_neg hnot_odd, add_zero, ha3_as, hs1, add_zero, gf2_add_self]
            · simp only [hnot_odd, ↓reduceIte]
              have hb2_exp : b2 ^ 4 + tailFrobSum d b2 =
                  (a1 ^ 4 + tailFrobSum d a1) + b1 ^ 4 := by
                dsimp only [b2]
                have h4 : (a1 + b1) ^ 4 = a1 ^ 4 + b1 ^ 4 := frobPow_map_add a1 b1 2
                have hts : tailFrobSum d (a1 + b1) = tailFrobSum d a1 + tailFrobSum d b1 := by
                  simp only [tailFrobSum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun r _ => frobPow_map_add a1 b1 r
                rw [h4, hts, hs1, add_zero]; abel
              have ha3_sq : a3 ^ 2 = b1 ^ 2 + frobTrace d a1 := by
                dsimp only [a3]; rw [add_pow_char, htr_sq]
              rw [hb2_exp, ha3_sq]
              calc a1 + a1 ^ 2 + (b1 ^ 2 + frobTrace d a1) + (a1 ^ 4 + tailFrobSum d a1 + b1 ^ 4) +
                    (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
                      frobPow b1 (d + 1 - s))
                  = ((a1 + a1 ^ 2 + (a1 ^ 4 + tailFrobSum d a1)) + frobTrace d a1) +
                    (((∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
                      frobPow b1 (d + 1 - s)) + b1 ^ 4) + b1 ^ 2) := by abel
                _ = 0 := by
                    rw [frobTrace_split3 hd3, gf2_add_self, hodd_b1, gf2_add_self, add_zero]),
            (by
              rw [hryx, h4zero]
              have hs1 : a1 + b1 + b2 = 0 := by
                dsimp only [b2]; exact gf2_add_self (a1 + b1)
              have hs2 : a4 + b3 + b4 = 0 := by
                dsimp only [b4]; exact gf2_add_self _
              have ha3_b1 : (a3 + a3 ^ 2) + (b1 + b1 ^ 2) = 0 := by
                dsimp only [a3]
                rw [add_pow_char, frobTrace_sq hd0 a1]
                calc b1 + frobTrace d a1 + (b1 ^ 2 + frobTrace d a1) + (b1 + b1 ^ 2)
                    = (frobTrace d a1 + frobTrace d a1) + ((b1 + b1 ^ 2) + (b1 + b1 ^ 2)) := by
                      abel
                  _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
              have hc3 : a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4 +
                  (if d % 2 = 1 then 0 else b4 ^ 2) = 0 := by
                rw [if_neg hnot_odd]
                have hsq : (a4 + b3 + b4) ^ 2 = a4 ^ 2 + b3 ^ 2 + b4 ^ 2 := by
                  rw [add_pow_char, add_pow_char]
                calc a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4 + b4 ^ 2
                    = (a4 + b3 + b4) + (a4 + b3 + b4) ^ 2 := by rw [hsq]; abel
                  _ = 0 := by simp [hs2]
              have hc4 : (a3 + a3 ^ 2) + a4 + (b1 + b1 ^ 2) + b3 +
                  (if d % 2 = 1 then b3 ^ 2 else 0) + b4 = 0 := by
                rw [if_neg hnot_odd]
                calc (a3 + a3 ^ 2) + a4 + (b1 + b1 ^ 2) + b3 + 0 + b4
                    = ((a3 + a3 ^ 2) + (b1 + b1 ^ 2)) + (a4 + b3 + b4) := by abel
                  _ = 0 := by rw [ha3_b1, hs2, add_zero]
              exact ⟨by simp [hs1], by simp [hs1], hc3, hc4⟩),
            (by
              rw [hrym, tailFrobSum_eq_zero_of_mem_f8TraceKer hd3 hb1, single_zero])⟩
        left_inv := fun ⟨⟨dx, dy⟩, hv⟩ => by
          rcases hv with ⟨hdx, hdy, ex2, eyx, eym⟩
          have hdecX := weight1_decomp_ge3 hd3 hdx
          have hdecY := weight1_decomp_ge3 hd3 hdy
          set a1 := dx 1 0; set a2 := dx 0 1
          set a3 := dx 0 ⟨d + 1, by omega⟩; set a4 := dx 1 ⟨d, by omega⟩
          set b1 := dy 1 0; set b2 := dy 0 1
          set b3 := dy 0 ⟨d + 1, by omega⟩; set b4 := dy 1 ⟨d, by omega⟩
          rw [hdecX, hdecY] at ex2 eyx
          rw [hdecY, hrym] at eym
          have hs1 : tailFrobSum d b1 = 0 := by
            simpa [single] using congrFun (congrFun eym 1) ⟨d + 2, by omega⟩
          have hb1 : b1 ∈ f8TraceKer d := (tailFrobSum_eq_zero_of_even_iff hd4 heven b1).mp hs1
          rw [hrx2, h4zero] at ex2
          rw [hryx, h4zero] at eyx
          have ha2 : a2 = 0 := eq_zero_of_pow_eq_zero ex2.2.1
          have hb2 : b2 = a1 + b1 := by
            have h : (a1 + b1 + b2) + (a2 + a2 ^ 2) = 0 := eyx.2.1
            rw [ha2, zero_pow (by omega : 2 ≠ 0), add_zero, add_zero] at h
            exact ((heq0 (a1 + b1) b2).mp h).symm
          have ha3_as : a3 + a3 ^ 2 = b1 ^ 4 := by
            have h := ex2.2.2.1
            simp only [hnot_odd, ↓reduceIte, add_zero] at h
            change (a3 + a3 ^ 2) + (b1 ^ 4 + tailFrobSum d b1) = 0 at h
            rw [hs1, add_zero] at h
            exact (heq0 (a3 + a3 ^ 2) (b1 ^ 4)).mp h
          have ha3_diff : (a3 + b1) + (a3 + b1) ^ 2 = 0 := by
            rw [add_pow_char]
            have h0 : b1 + b1 ^ 2 + b1 ^ 4 = 0 := hb1
            calc a3 + b1 + (a3 ^ 2 + b1 ^ 2) = (a3 + a3 ^ 2) + (b1 + b1 ^ 2) := by abel
              _ = b1 + b1 ^ 2 + b1 ^ 4 := by rw [ha3_as]; abel
              _ = 0 := h0
          have ha3_sq : (a3 + b1) ^ 2 = a3 + b1 := by
            rcases add_sq_eq_zero_iff.mp ha3_diff with h | h <;> simp [h]
          have ha3 : a3 = b1 + frobTrace d a1 := by
            have h := ex2.2.2.2
            simp only [hnot_odd, ↓reduceIte] at h
            have hb2_exp : b2 ^ 4 + tailFrobSum d b2 = (a1 ^ 4 + tailFrobSum d a1) + b1 ^ 4 := by
              rw [hb2, show (a1 + b1) ^ 4 = a1 ^ 4 + b1 ^ 4 from frobPow_map_add a1 b1 2]
              have hts : tailFrobSum d (a1 + b1) = tailFrobSum d a1 + tailFrobSum d b1 := by
                simp only [tailFrobSum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun r _ => frobPow_map_add a1 b1 r
              rw [hts, hs1, add_zero]; abel
            have hodd_b1 := oddFrobSum_f8TraceKer hd3 hb1
            rw [if_pos heven] at hodd_b1
            rw [hb2_exp] at h
            have h' : frobTrace d a1 + (a3 ^ 2 + b1 ^ 2) = 0 := by
              rw [← h, ← frobTrace_split3 hd3]
              have hsum : a1 + a1 ^ 2 + (a1 ^ 4 + tailFrobSum d a1) + (a3 ^ 2 + b1 ^ 2) =
                  a1 + a1 ^ 2 + a3 ^ 2 + (a1 ^ 4 + tailFrobSum d a1 + b1 ^ 4) +
                    (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
                      frobPow b1 (d + 1 - s)) := by
                have hob : (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
                    frobPow b1 (d + 1 - s)) + b1 ^ 4 = b1 ^ 2 := hodd_b1
                rw [← hob]; abel
              exact hsum
            rw [← add_pow_char, ha3_sq] at h'
            have h'' := (heq0 _ _).mp h'
            calc a3 = (a3 + b1) + b1 := by rw [add_assoc, gf2_add_self, add_zero]
              _ = b1 + frobTrace d a1 := by rw [← h'', add_comm]
          have hb4 : b4 = a4 + b3 := by
            have h := eyx.2.2.2
            simp only [hnot_odd, ↓reduceIte, add_zero] at h
            have hc : (a3 + a3 ^ 2) + (b1 + b1 ^ 2) = 0 := by
              rw [ha3_as]; convert (show b1 + b1 ^ 2 + b1 ^ 4 = 0 from hb1) using 1; abel
            have h' : (a4 + b3) + b4 = 0 := by
              rw [← h, ← zero_add ((a4 + b3) + b4), ← hc]; abel
            exact ((heq0 _ _).mp h').symm
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · change mkVec a1 0 (b1 + frobTrace d a1) a4 = dx
            rw [← ha2, ← ha3]; exact hdecX.symm
          · change mkVec b1 (a1 + b1) b3 (a4 + b3) = dy
            rw [← hb2, ← hb4]; exact hdecY.symm
        right_inv := fun ⟨a1, a4, b3, ⟨b1, hb1⟩⟩ => by
          have hs : ∀ c1 c2 c3 c4 : L,
              (mkVec c1 c2 c3 c4 1 0 = c1) ∧ (mkVec c1 c2 c3 c4 1 ⟨d, by omega⟩ = c4) ∧
              (mkVec c1 c2 c3 c4 0 ⟨d + 1, by omega⟩ = c3) := fun c1 c2 c3 c4 => by
            simp [mkVec, single, Fin.ext_iff, show (0 : ℕ) ≠ d by omega,
              show d ≠ 0 by omega]
          ext
          · exact (hs _ _ _ _).1
          · exact (hs _ _ _ _).2.1
          · exact (hs _ _ _ _).2.2
          · exact (hs _ _ _ _).1 }
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, Nat.card_prod, hcardL, hcardW3]
    simp only [← pow_add]; congr 1
    generalize (if 3 ∣ d then 2 else 0) = t; ring
  · have hodd_mod : d % 2 = 1 := by rw [Nat.dvd_iff_mod_eq_zero] at h2d; omega
    have hnot_even : ¬ Even d := fun ⟨q, hq⟩ => by omega
    let Ktr := LinearMap.ker (frobTraceZMod d)
    have hcardKtr : Nat.card Ktr = 2 ^ (d - 1) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (frobTraceZMod d)
      have htop : LinearMap.range (frobTraceZMod d) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro c
        obtain ⟨θ, hθ⟩ := frobTrace_surjective hd0
        fin_cases c
        · exact ⟨0, if_pos (frobTrace_zero d)⟩
        · exact ⟨θ, if_neg (hθ.symm ▸ one_ne_zero)⟩
      rw [htop, finrank_top, Module.finrank_self, GaloisField.finrank 2 hd0] at h1
      have hfr : Module.finrank (ZMod 2) Ktr = d - 1 := Nat.eq_sub_of_add_eq' h1
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2, hfr]
    let eqv : {p : FrobAlg d × FrobAlg d // IsValidBimodPair p.1 p.2} ≃
        Ktr × L × L × f8TraceKer d :=
      { toFun := fun ⟨⟨dx, dy⟩, hv⟩ =>
          let a1 := dx 1 0; let a3 := dx 0 ⟨d + 1, by omega⟩; let a4 := dx 1 ⟨d, by omega⟩
          let b1 := dy 1 0; let b2 := dy 0 1
          let b3 := dy 0 ⟨d + 1, by omega⟩; let b4 := dy 1 ⟨d, by omega⟩
          have hall : b1 ∈ f8TraceKer d ∧ frobTrace d a1 = 0 := by
            rcases hv with ⟨hdx, hdy, ex2, eyx, eym⟩
            have hdecX := weight1_decomp_ge3 hd3 hdx
            have hdecY := weight1_decomp_ge3 hd3 hdy
            rw [hdecX, hdecY, hrx2, h4zero] at ex2
            rw [hdecX, hdecY, hryx, h4zero] at eyx
            rw [hdecY, hrym] at eym
            have hs1 : tailFrobSum d b1 = 0 := by
              simpa [single] using congrFun (congrFun eym 1) ⟨d + 2, by omega⟩
            obtain ⟨v, hv_raw⟩ := frobPow_surjective hd0 1 a3
            have hv_sq : v ^ 2 = a3 := (frobPow_one v).symm.trans hv_raw
            let a4' := a4 + (v + v ^ 2)
            let z := b3 + (v + v ^ 2)
            let b4' := b4 + (z + z ^ 2)
            have ha4' : a4' ^ 2 = b1 ^ 4 := by
              have h := ex2.2.2.1
              simp only [hodd_mod, ↓reduceIte] at h
              change (a3 + a3 ^ 2 + a4 ^ 2) + (b1 ^ 4 + tailFrobSum d b1) = 0 at h
              rw [hs1, add_zero] at h
              have hsq : a4' ^ 2 = a3 + a3 ^ 2 + a4 ^ 2 := by
                dsimp only [a4']
                rw [add_pow_char, add_pow_char, hv_sq]; abel
              rw [hsq]; exact (heq0 _ _).mp h
            have hb4'_sum : a4' + b4' = b1 + b1 ^ 2 := by
              have h := eyx.2.2.2
              simp only [hodd_mod, ↓reduceIte] at h
              have hlin : a4' + b4' = (a3 + a3 ^ 2) + a4 + b3 + b3 ^ 2 + b4 := by
                dsimp only [a4', b4', z]
                rw [add_pow_char, add_pow_char, hv_sq]
                have c1 := gf2_add_self (v + a3)
                calc a4 + (v + a3) + (b4 + (b3 + (v + a3) + (b3 ^ 2 + (a3 + a3 ^ 2))))
                    = ((v + a3) + (v + a3)) + ((a3 + a3 ^ 2) + a4 + b3 + b3 ^ 2 + b4) := by
                      abel
                  _ = _ := by rw [c1, zero_add]
              rw [hlin]
              refine (heq0 _ _).mp ?_
              rw [← h]; abel
            have ha4'_sq : a4' ^ 2 = a4' + b4' := by
              have h := eyx.2.2.1
              simp only [hodd_mod, ↓reduceIte, add_zero] at h
              have hlin : a4' + a4' ^ 2 + b4' = a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4 := by
                dsimp only [a4', b4', z]
                simp only [add_pow_char]
                have c1 := gf2_add_self (v + v ^ 2)
                have c2 := gf2_add_self (v ^ 2 + (v ^ 2) ^ 2)
                calc a4 + (v + v ^ 2) + (a4 ^ 2 + (v ^ 2 + (v ^ 2) ^ 2)) +
                      (b4 + (b3 + (v + v ^ 2) + (b3 ^ 2 + (v ^ 2 + (v ^ 2) ^ 2))))
                    = ((v + v ^ 2) + (v + v ^ 2)) +
                      ((v ^ 2 + (v ^ 2) ^ 2) + (v ^ 2 + (v ^ 2) ^ 2)) +
                      (a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4) := by abel
                  _ = _ := by rw [c1, c2, zero_add, zero_add]
              change a4 + a4 ^ 2 + b3 + b3 ^ 2 + b4 = 0 at h
              rw [← hlin] at h
              refine (heq0 _ _).mp ?_
              rw [← h]; abel
            have hb1 : b1 ∈ f8TraceKer d := by
              change b1 + b1 ^ 2 + b1 ^ 4 = 0
              rw [← ha4', ← hb4'_sum, ha4'_sq, gf2_add_self]
            have ha2 : dx 0 1 = 0 := eq_zero_of_pow_eq_zero ex2.2.1
            have hb2 : b2 = a1 + b1 := by
              have h : (a1 + b1 + b2) + (dx 0 1 + (dx 0 1) ^ 2) = 0 := eyx.2.1
              rw [ha2, zero_pow (by omega : 2 ≠ 0), add_zero, add_zero, add_comm] at h
              exact (heq0 _ _).mp h
            have htr_a1 : frobTrace d a1 = 0 := by
              have h := ex2.2.2.2
              simp only [hodd_mod, ↓reduceIte, add_zero] at h
              have hb2_exp : b2 ^ 4 + tailFrobSum d b2 =
                  (a1 ^ 4 + tailFrobSum d a1) + b1 ^ 4 := by
                rw [hb2, show (a1 + b1) ^ 4 = a1 ^ 4 + b1 ^ 4 from frobPow_map_add a1 b1 2]
                have hts : tailFrobSum d (a1 + b1) = tailFrobSum d a1 + tailFrobSum d b1 := by
                  simp only [tailFrobSum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun r _ => frobPow_map_add a1 b1 r
                rw [hts, hs1, add_zero]; abel
              have hodd_b1 := oddFrobSum_f8TraceKer hd3 hb1
              rw [if_neg hnot_even] at hodd_b1
              rw [hb2_exp] at h
              rw [← frobTrace_split3 hd3, ← h]
              calc a1 + a1 ^ 2 + (a1 ^ 4 + tailFrobSum d a1)
                  = a1 + a1 ^ 2 + (a1 ^ 4 + tailFrobSum d a1) + 0 := by rw [add_zero]
                _ = _ := by rw [← hodd_b1]; abel
            exact ⟨hb1, htr_a1⟩
          ⟨⟨a1, (frobTraceZMod_eq_zero_iff a1).mpr hall.2⟩, a3, b3, ⟨b1, hall.1⟩⟩
        invFun := fun ⟨⟨a1, ha1⟩, a3, b3, ⟨b1, hb1⟩⟩ =>
          let v := (frobPow_surjective hd0 1 a3).choose
          let a4 := b1 ^ 2 + (v + v ^ 2)
          let z := b3 + (v + v ^ 2)
          let b4 := b1 + (z + z ^ 2)
          let b2 := a1 + b1
          ⟨⟨mkVec a1 0 a3 a4, mkVec b1 b2 b3 b4⟩, hmk_wt _ _ _ _, hmk_wt _ _ _ _, by
            have hv_sq : v ^ 2 = a3 :=
              (frobPow_one v).symm.trans (frobPow_surjective hd0 1 a3).choose_spec
            have htra1 : frobTrace d a1 = 0 := (frobTraceZMod_eq_zero_iff a1).mp ha1
            have hs1 : tailFrobSum d b1 = 0 := tailFrobSum_eq_zero_of_mem_f8TraceKer hd3 hb1
            have hodd_b1 := oddFrobSum_f8TraceKer hd3 hb1
            rw [if_neg hnot_even] at hodd_b1
            rw [hrx2, h4zero]
            refine ⟨by simp, by simp, ?_, ?_⟩
            · simp only [hodd_mod, ↓reduceIte, hs1, add_zero]
              dsimp only [a4]
              rw [add_pow_char, add_pow_char, hv_sq, ← pow_mul]
              calc a3 + a3 ^ 2 + (b1 ^ 4 + (a3 + a3 ^ 2)) + b1 ^ 4
                  = ((a3 + a3 ^ 2) + (a3 + a3 ^ 2)) + (b1 ^ 4 + b1 ^ 4) := by abel
                _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
            · simp only [hodd_mod, ↓reduceIte, add_zero]
              have hb2_exp : b2 ^ 4 + tailFrobSum d b2 =
                  (a1 ^ 4 + tailFrobSum d a1) + b1 ^ 4 := by
                dsimp only [b2]
                rw [show (a1 + b1) ^ 4 = a1 ^ 4 + b1 ^ 4 from frobPow_map_add a1 b1 2]
                have hts : tailFrobSum d (a1 + b1) = tailFrobSum d a1 + tailFrobSum d b1 := by
                  simp only [tailFrobSum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun r _ => frobPow_map_add a1 b1 r
                rw [hts, hs1, add_zero]; abel
              rw [hb2_exp]
              calc a1 + a1 ^ 2 + (a1 ^ 4 + tailFrobSum d a1 + b1 ^ 4) +
                    (∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
                      frobPow b1 (d + 1 - s))
                  = (a1 + a1 ^ 2 + (a1 ^ 4 + tailFrobSum d a1)) +
                    ((∑ s ∈ (Finset.range (d + 2)).filter (fun s => s % 2 = 1),
                      frobPow b1 (d + 1 - s)) + b1 ^ 4) := by abel
                _ = 0 := by rw [frobTrace_split3 hd3, htra1, hodd_b1, add_zero],
            by
              have hv_sq : v ^ 2 = a3 :=
                (frobPow_one v).symm.trans (frobPow_surjective hd0 1 a3).choose_spec
              rw [hryx, h4zero]
              have hs0 : a1 + b1 + b2 = 0 := gf2_add_self (a1 + b1)
              have h0 : b1 + b1 ^ 2 + b1 ^ 4 = 0 := hb1
              refine ⟨by simp [hs0], by simp [hs0], ?_, ?_⟩
              · simp only [hodd_mod, ↓reduceIte, add_zero]
                dsimp only [a4, b4, z]
                simp only [add_pow_char, ← pow_mul]
                have c1 := gf2_add_self (v + v ^ 2)
                have c2 := gf2_add_self (v ^ 2 + v ^ 4)
                have c3 := gf2_add_self (b3 + b3 ^ 2)
                calc b1 ^ 2 + (v + v ^ 2) + (b1 ^ 4 + (v ^ 2 + v ^ 4)) + b3 + b3 ^ 2 +
                      (b1 + (b3 + (v + v ^ 2) + (b3 ^ 2 + (v ^ 2 + v ^ 4))))
                    = ((v + v ^ 2) + (v + v ^ 2)) + ((v ^ 2 + v ^ 4) + (v ^ 2 + v ^ 4)) +
                      ((b3 + b3 ^ 2) + (b3 + b3 ^ 2)) + (b1 + b1 ^ 2 + b1 ^ 4) := by abel
                  _ = 0 := by rw [c1, c2, c3, h0, add_zero, add_zero, add_zero]
              · simp only [hodd_mod, ↓reduceIte]
                dsimp only [a4, b4, z]
                simp only [add_pow_char, hv_sq]
                calc a3 + a3 ^ 2 + (b1 ^ 2 + (v + a3)) + (b1 + b1 ^ 2) + b3 + b3 ^ 2 +
                      (b1 + (b3 + (v + a3) + (b3 ^ 2 + (a3 + a3 ^ 2))))
                    = (v + v) + (a3 + a3) + ((a3 + a3 ^ 2) + (a3 + a3 ^ 2)) +
                      ((b3 + b3 ^ 2) + (b3 + b3 ^ 2)) + ((b1 + b1 ^ 2) + (b1 + b1 ^ 2)) := by abel
                  _ = 0 := by
                      rw [gf2_add_self v, gf2_add_self a3, gf2_add_self (a3 + a3 ^ 2),
                        gf2_add_self (b3 + b3 ^ 2), gf2_add_self (b1 + b1 ^ 2)]
                      simp only [add_zero],
            by
              rw [hrym, tailFrobSum_eq_zero_of_mem_f8TraceKer hd3 hb1, single_zero]⟩
        left_inv := fun ⟨⟨dx, dy⟩, hv⟩ => by
          rcases hv with ⟨hdx, hdy, ex2, eyx, eym⟩
          have hdecX := weight1_decomp_ge3 hd3 hdx
          have hdecY := weight1_decomp_ge3 hd3 hdy
          set a1 := dx 1 0; set a2 := dx 0 1
          set a3 := dx 0 ⟨d + 1, by omega⟩; set a4 := dx 1 ⟨d, by omega⟩
          set b1 := dy 1 0; set b2 := dy 0 1
          set b3 := dy 0 ⟨d + 1, by omega⟩; set b4 := dy 1 ⟨d, by omega⟩
          set v := (frobPow_surjective hd0 1 a3).choose
          have hv_sq : v ^ 2 = a3 :=
            (frobPow_one v).symm.trans (frobPow_surjective hd0 1 a3).choose_spec
          rw [hdecX, hdecY, hrx2, h4zero] at ex2
          rw [hdecX, hdecY, hryx, h4zero] at eyx
          rw [hdecY, hrym] at eym
          have hs1 : tailFrobSum d b1 = 0 := by
            simpa [single] using congrFun (congrFun eym 1) ⟨d + 2, by omega⟩
          have ha2 : a2 = 0 := eq_zero_of_pow_eq_zero ex2.2.1
          have hb2 : b2 = a1 + b1 := by
            have h : (a1 + b1 + b2) + (a2 + a2 ^ 2) = 0 := eyx.2.1
            rw [ha2, zero_pow (by omega : 2 ≠ 0), add_zero, add_zero] at h
            exact ((heq0 (a1 + b1) b2).mp h).symm
          have ha4 : a4 = b1 ^ 2 + (v + v ^ 2) := by
            have h := ex2.2.2.1
            simp only [hodd_mod, ↓reduceIte] at h
            change a3 + a3 ^ 2 + a4 ^ 2 + (b1 ^ 4 + tailFrobSum d b1) = 0 at h
            rw [hs1, add_zero] at h
            have hsq : (a4 + (b1 ^ 2 + (v + v ^ 2))) ^ 2 = 0 := by
              have h4 : (b1 ^ 2) ^ 2 = b1 ^ 4 := by rw [← pow_mul]
              rw [add_pow_char, add_pow_char, h4, add_pow_char, hv_sq]
              calc a4 ^ 2 + (b1 ^ 4 + (a3 + a3 ^ 2))
                  = (a3 + a3 ^ 2 + a4 ^ 2 + b1 ^ 4) + (a4 ^ 2 + (b1 ^ 4 + (a3 + a3 ^ 2))) := by
                    rw [h, zero_add]
                _ = (a4 ^ 2 + a4 ^ 2) + (b1 ^ 4 + b1 ^ 4) +
                    ((a3 + a3 ^ 2) + (a3 + a3 ^ 2)) := by abel
                _ = 0 := by
                    have c1 := gf2_add_self (a4 ^ 2)
                    have c2 := gf2_add_self (b1 ^ 4)
                    have c3 := gf2_add_self (a3 + a3 ^ 2)
                    rw [c1, c2, c3]; abel
            exact (heq0 _ _).mp (eq_zero_of_pow_eq_zero hsq)
          have hb4 : b4 = b1 + ((b3 + (v + v ^ 2)) + (b3 + (v + v ^ 2)) ^ 2) := by
            have h := eyx.2.2.2
            simp only [hodd_mod, ↓reduceIte] at h
            change (a3 + a3 ^ 2) + a4 + (b1 + b1 ^ 2) + b3 + b3 ^ 2 + b4 = 0 at h
            rw [ha4] at h
            refine (heq0 _ _).mp ?_
            simp only [add_pow_char, hv_sq] at h ⊢
            calc b4 + (b1 + (b3 + (v + a3) + (b3 ^ 2 + (a3 + a3 ^ 2))))
                = (a3 + a3 ^ 2 + (b1 ^ 2 + (v + a3)) + (b1 + b1 ^ 2) + b3 + b3 ^ 2 + b4) +
                  (b4 + (b1 + (b3 + (v + a3) + (b3 ^ 2 + (a3 + a3 ^ 2))))) := by rw [h, zero_add]
              _ = (b4 + b4) + (v + v) + (a3 + a3) + ((a3 + a3 ^ 2) + (a3 + a3 ^ 2)) +
                  ((b3 + b3 ^ 2) + (b3 + b3 ^ 2)) + ((b1 + b1 ^ 2) + (b1 + b1 ^ 2)) := by abel
              _ = 0 := by
                  have c1 := gf2_add_self b4
                  have c2 := gf2_add_self v
                  have c3 := gf2_add_self a3
                  have c4 := gf2_add_self (a3 + a3 ^ 2)
                  have c5 := gf2_add_self (b3 + b3 ^ 2)
                  have c6 := gf2_add_self (b1 + b1 ^ 2)
                  rw [c1, c2, c3, c4, c5, c6]; abel
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · change mkVec a1 0 a3 (b1 ^ 2 + (v + v ^ 2)) = dx
            rw [← ha2, ← ha4]; exact hdecX.symm
          · change mkVec b1 (a1 + b1) b3 _ = dy
            rw [← hb2, ← hb4]; exact hdecY.symm
        right_inv := fun ⟨⟨a1, ha1⟩, a3, b3, ⟨b1, hb1⟩⟩ => by
          have h1ne : (1 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := fun h => by
            have h1 : ((1 : Fin (d + 3)) : ℕ) = d + 1 := congrArg Fin.val h
            have h2 : ((1 : Fin (d + 3)) : ℕ) = 1 := by
              change 1 % (d + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
            omega
          have hs : ∀ c1 c2 c3 c4 : L,
              mkVec c1 c2 c3 c4 1 0 = c1 ∧ mkVec c1 c2 c3 c4 0 ⟨d + 1, by omega⟩ = c3 :=
            fun c1 c2 c3 c4 => by
              simp [mkVec, single, h1ne.symm, Fin.ext_iff, show (0 : ℕ) ≠ d by omega]
          ext
          · exact (hs _ _ _ _).1
          · exact (hs _ _ _ _).2
          · exact (hs _ _ _ _).2
          · exact (hs _ _ _ _).1 }
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, Nat.card_prod, hcardKtr, hcardL,
      hcardW3]
    have hpow : 2 ^ (d - 1) * (2 ^ d * (2 ^ d * 2 ^ (if 3 ∣ d then 2 else 0))) =
        2 ^ (d - 1 + d + d + (if 3 ∣ d then 2 else 0)) := by
      simp only [pow_add]; ring
    rw [hpow]
    congr 1
    generalize (if 3 ∣ d then 2 else 0) = t; omega

/-- Exact `𝔽₂`-dimension of the `(L, L)`-bimodule derivation space for `d = 2`. -/
private lemma finrank_bimodDer_two : Module.finrank (ZMod 2) (bimodDerivations 2) = 10 := by
  have : NeZero 2 := inferInstance
  have : Finite (bimodDerivations 2) :=
    Finite.of_injective (fun D : bimodDerivations 2 => (D.1.1 : FrobAlg 2 → FrobAlg 2))
      (fun _ _ h => Subtype.ext (Subtype.ext (DFunLike.ext' h)))
  have hcard : Nat.card (bimodDerivations 2) = 2 ^ 10 := by
    rw [card_bimodDer_eq_validPairs]
    have hcardL : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by omega)
    have hgf2 : ∀ u : GaloisField 2 2, u ^ 4 = u := fun u => frobPow_card (by omega : 2 ≠ 0) u
    have heq0 : ∀ x y : GaloisField 2 2, x + y = 0 ↔ x = y := fun x y => by
      refine ⟨fun h => ?_, fun h => by rw [h, gf2_add_self]⟩
      calc x = x + y + y := by rw [add_assoc, gf2_add_self, add_zero]
        _ = y := by rw [h, zero_add]
    have hwt1 : ∀ a : FrobAlg 2, (∀ u, constL u * a = a * constL (u ^ 2)) ↔
        a 0 0 = 0 ∧ a 0 2 = 0 ∧ a 0 4 = 0 ∧ a 1 1 = 0 ∧ a 1 3 = 0 := fun a => by
      rw [show (∀ u, constL u * a = a * constL (u ^ 2)) ↔
        ∀ u, constL u * a = a * constL (frobPow u 1) by simp [frobPow_one], weight_iff]
      exact ⟨fun h => ⟨h 0 0 (by simp), h 0 2 (by simp), h 0 4 (by simp),
        h 1 1 (by simp), h 1 3 (by simp)⟩,
        fun ⟨a, b, c, e, f⟩ i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
    have hsum4 : ∀ u : GaloisField 2 2, ∑ s ∈ Finset.range 4, frobPow u (3 - s) = 0 := fun u => by
      have h2 : frobPow u 2 = u := hgf2 u
      have h3 : frobPow u 3 = u ^ 2 := by rw [frobPow_succ, h2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        show 3 - 0 = 3 from rfl, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
        Nat.sub_self, h3, h2, frobPow_one, frobPow_zero]
      calc u ^ 2 + u + u ^ 2 + u = (u + u) + (u ^ 2 + u ^ 2) := by abel
        _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
    have hsum5 : ∀ u : GaloisField 2 2, ∑ s ∈ Finset.range 5, frobPow u (4 - s) = u := fun u => by
      rw [Finset.sum_range_succ', show 4 - 0 = 4 from rfl,
        show frobPow u 4 = u by rw [show 4 = 2 + 2 from rfl, frobPow_add_period (by omega),
          frobPow_card (by omega)]]
      have hr : (∑ k ∈ Finset.range 4, frobPow u (4 - (k + 1))) =
          ∑ k ∈ Finset.range 4, frobPow u (3 - k) := rfl
      rw [hr, hsum4, zero_add]
    have hsum4_odd : ∀ u : GaloisField 2 2,
        ∑ s ∈ (Finset.range 4).filter (fun s => s % 2 = 1), frobPow u (3 - s) = 0 := fun u => by
      have hf : (Finset.range 4).filter (fun s => s % 2 = 1) = {1, 3} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hf, Finset.sum_insert (by simp), Finset.sum_singleton, show 3 - 1 = 2 from rfl,
        Nat.sub_self, show frobPow u 2 = u from hgf2 u, frobPow_zero, gf2_add_self]
    have hdec_w1 : ∀ a : FrobAlg 2,
        a 0 0 = 0 → a 0 2 = 0 → a 0 4 = 0 → a 1 1 = 0 → a 1 3 = 0 →
        a = single 0 1 (a 0 1) + single 0 3 (a 0 3) +
          single 1 0 (a 1 0) + single 1 2 (a 1 2) + single 1 4 (a 1 4) := fun a h1 h2 h3 h4 h5 => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [single, h1, h2, h3, h4, h5]
    have hcX : ∀ a : FrobAlg 2,
        a 0 0 = 0 → a 0 2 = 0 → a 0 4 = 0 → a 1 1 = 0 → a 1 3 = 0 →
        a * genX 2 + genX 2 * a =
          single 1 1 (a 0 1 + (a 0 1) ^ 2) + single 0 2 ((a 0 1) ^ 2) +
          single 1 3 (a 0 3 + (a 0 3) ^ 2) +
          single 0 4 (a 1 0 + (a 1 0) ^ 2 + (a 0 3) ^ 2) := fun a h1 h2 h3 h4 h5 => by
      conv_lhs => rw [hdec_w1 a h1 h2 h3 h4 h5]
      calc _ = (single 0 1 (a 0 1) * genX 2 + genX 2 * single 0 1 (a 0 1)) +
            (single 0 3 (a 0 3) * genX 2 + genX 2 * single 0 3 (a 0 3)) +
            (single 1 0 (a 1 0) * genX 2 + genX 2 * single 1 0 (a 1 0)) +
            (single 1 2 (a 1 2) * genX 2 + genX 2 * single 1 2 (a 1 2)) +
            (single 1 4 (a 1 4) * genX 2 + genX 2 * single 1 4 (a 1 4)) := by
            simp only [add_mul, mul_add]; abel
        _ = _ := by
            simp only [comm_single_genX]
            ext i j; (fin_cases i <;> fin_cases j <;> simp [single, trunc]); abel
    have hcY : ∀ a : FrobAlg 2,
        a 0 0 = 0 → a 0 2 = 0 → a 0 4 = 0 → a 1 1 = 0 → a 1 3 = 0 →
        a * genY 2 + genY 2 * a =
          single 1 1 (a 1 0 + (a 1 0) ^ 2) + single 0 2 (a 1 0 + a 0 1 + (a 0 1) ^ 2) +
          single 1 3 (a 1 2 + (a 1 2) ^ 2) +
          single 0 4 (a 0 3 + (a 0 3) ^ 2 + a 1 2) := fun a h1 h2 h3 h4 h5 => by
      conv_lhs => rw [hdec_w1 a h1 h2 h3 h4 h5]
      calc _ = (single 0 1 (a 0 1) * genY 2 + genY 2 * single 0 1 (a 0 1)) +
            (single 0 3 (a 0 3) * genY 2 + genY 2 * single 0 3 (a 0 3)) +
            (single 1 0 (a 1 0) * genY 2 + genY 2 * single 1 0 (a 1 0)) +
            (single 1 2 (a 1 2) * genY 2 + genY 2 * single 1 2 (a 1 2)) +
            (single 1 4 (a 1 4) * genY 2 + genY 2 * single 1 4 (a 1 4)) := by
            simp only [add_mul, mul_add]; abel
        _ = _ := by
            simp only [comm_single_genY]
            ext i j; (fin_cases i <;> fin_cases j <;> simp [single, trunc]); abel
    have hvp : ∀ dx dy : FrobAlg 2, IsValidBimodPair dx dy ↔
        (dx 0 0 = 0 ∧ dx 0 2 = 0 ∧ dx 0 4 = 0 ∧ dx 1 1 = 0 ∧ dx 1 3 = 0) ∧
        (dy 0 0 = 0 ∧ dy 0 2 = 0 ∧ dy 0 4 = 0 ∧ dy 1 1 = 0 ∧ dy 1 3 = 0) ∧
        dx 0 1 = 0 ∧ dy 1 0 = 0 ∧ dy 0 1 = dx 1 0 ∧
        dx 0 3 = dx 1 0 + (dx 1 0) ^ 2 ∧ dy 1 2 = dx 1 2 + dy 0 3 := fun dx dy => by
      simp only [IsValidBimodPair, hwt1]
      have hexpand : ∀ (hx : dx 0 0 = 0 ∧ dx 0 2 = 0 ∧ dx 0 4 = 0 ∧ dx 1 1 = 0 ∧ dx 1 3 = 0)
          (hy : dy 0 0 = 0 ∧ dy 0 2 = 0 ∧ dy 0 4 = 0 ∧ dy 1 1 = 0 ∧ dy 1 3 = 0),
          (dx * genX 2 + genX 2 * dx + yPowDer dy 4 =
            single 1 1 (dx 0 1 + (dx 0 1) ^ 2) + single 0 2 ((dx 0 1) ^ 2) +
            single 1 3 (dx 0 3 + (dx 0 3) ^ 2) +
            single 0 4 (dx 1 0 + (dx 1 0) ^ 2 + (dx 0 3) ^ 2)) ∧
          (yPowDer dy 5 = single 1 4 (dy 1 0)) ∧
          (dy * genX 2 + genY 2 * dx + dx * genY 2 + genX 2 * dy + yPowDer dy 2 =
            single 1 1 ((dx 1 0 + dy 1 0 + dy 0 1) + (dx 1 0 + dy 1 0 + dy 0 1) ^ 2) +
            single 0 2 (dx 1 0 + dy 1 0 + dy 0 1 + (dx 0 1 + (dx 0 1) ^ 2)) +
            single 1 3 ((dx 1 2 + dy 0 3 + dy 1 2) + (dx 1 2 + dy 0 3 + dy 1 2) ^ 2) +
            single 0 4 ((dx 0 3 + (dx 0 3) ^ 2) + (dy 1 0 + (dy 1 0) ^ 2) +
              (dx 1 2 + dy 0 3 + dy 1 2))) := by
        rintro ⟨x00, x02, x04, x11, x13⟩ ⟨y00, y02, y04, y11, y13⟩
        have hdy_eq := hdec_w1 dy y00 y02 y04 y11 y13
        have hyp4 : yPowDer dy 4 = 0 := by
          conv_lhs => rw [hdy_eq]
          simp only [yPowDer_add, yPowDer_single0, yPowDer_single1 _ _ (by omega : 1 ≤ 4),
            show (4 : ℕ) ≠ 0 by omega, show 4 - 1 = 3 from rfl,
            hsum4, hsum4_odd, trunc_zero, add_zero, ↓reduceIte]
        have hyp5 : yPowDer dy 5 = single 1 4 (dy 1 0) := by
          conv_lhs => rw [hdy_eq]
          simp only [yPowDer_add, yPowDer_single0, yPowDer_single1 _ _ (by omega : 1 ≤ 5),
            show (5 : ℕ) ≠ 0 by omega, ↓reduceIte, Fin.val_zero, Fin.val_one,
            show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((2 : Fin 5) : ℕ) = 2 from rfl,
            show ((4 : Fin 5) : ℕ) = 4 from rfl, hsum5,
            trunc_of_ge _ (by omega : 2 + 3 ≤ 5), trunc_of_ge _ (by omega : 2 + 3 ≤ 6),
            trunc_of_ge _ (by omega : 2 + 3 ≤ 7), trunc_of_ge _ (by omega : 2 + 3 ≤ 8),
            trunc_of_ge _ (by omega : 2 + 3 ≤ 9), add_zero, zero_add]
          exact dif_pos (by omega)
        refine ⟨by rw [hyp4, add_zero, hcX dx x00 x02 x04 x11 x13], hyp5, ?_⟩
        have hr : dy * genX 2 + genY 2 * dx + dx * genY 2 + genX 2 * dy + yPowDer dy 2 =
            (dx * genY 2 + genY 2 * dx) + (dy * genX 2 + genX 2 * dy) +
            (dy * genY 2 + genY 2 * dy) := by
          simp only [yPowDer, pow_zero, one_mul, zero_mul, zero_add, pow_one]; abel
        rw [hr, hcY dx x00 x02 x04 x11 x13, hcX dy y00 y02 y04 y11 y13, hcY dy y00 y02 y04 y11 y13]
        have h4eq : ∀ p1 p2 p3 p4 q1 q2 q3 q4 : GaloisField 2 2,
            p1 = q1 → p2 = q2 → p3 = q3 → p4 = q4 →
            single (d := 2) 1 1 p1 + single 0 2 p2 + single 1 3 p3 + single 0 4 p4 =
            single 1 1 q1 + single 0 2 q2 + single 1 3 q3 + single 0 4 q4 := by
          rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
        calc _ = single (d := 2) 1 1 ((dx 1 0 + (dx 1 0) ^ 2) + (dy 0 1 + (dy 0 1) ^ 2) +
                  (dy 1 0 + (dy 1 0) ^ 2)) +
                single 0 2 ((dx 1 0 + dx 0 1 + (dx 0 1) ^ 2) + (dy 0 1) ^ 2 +
                  (dy 1 0 + dy 0 1 + (dy 0 1) ^ 2)) +
                single 1 3 ((dx 1 2 + (dx 1 2) ^ 2) + (dy 0 3 + (dy 0 3) ^ 2) +
                  (dy 1 2 + (dy 1 2) ^ 2)) +
                single 0 4 ((dx 0 3 + (dx 0 3) ^ 2 + dx 1 2) +
                  (dy 1 0 + (dy 1 0) ^ 2 + (dy 0 3) ^ 2) +
                  (dy 0 3 + (dy 0 3) ^ 2 + dy 1 2)) := by
              simp only [single_add]; abel
          _ = _ := h4eq _ _ _ _ _ _ _ _ (by simp only [add_pow_char]; abel)
              (by
                calc _ = ((dy 0 1) ^ 2 + (dy 0 1) ^ 2) +
                      (dx 1 0 + dy 1 0 + dy 0 1 + (dx 0 1 + (dx 0 1) ^ 2)) := by abel
                  _ = _ := by rw [gf2_add_self, zero_add])
              (by simp only [add_pow_char]; abel)
              (by
                calc _ = ((dy 0 3) ^ 2 + (dy 0 3) ^ 2) +
                      (dx 0 3 + (dx 0 3) ^ 2 + (dy 1 0 + (dy 1 0) ^ 2) +
                        (dx 1 2 + dy 0 3 + dy 1 2)) := by abel
                  _ = _ := by rw [gf2_add_self, zero_add])
      refine ⟨fun ⟨hx, hy, e1, e2, e3⟩ => ⟨hx, hy, ?_⟩, fun ⟨hx, hy, r⟩ => ⟨hx, hy, ?_⟩⟩
      · obtain ⟨p1, p3, p2⟩ := hexpand hx hy
        rw [p1] at e1; rw [p2] at e2; rw [p3] at e3
        have hx01_sq : (dx 0 1) ^ 2 = 0 := by simpa [single] using congrFun (congrFun e1 0) 2
        have hx01 : dx 0 1 = 0 := eq_zero_of_pow_eq_zero hx01_sq
        have hy10 : dy 1 0 = 0 := by simpa [single] using congrFun (congrFun e3 1) 4
        have hy01 : dy 0 1 = dx 1 0 := by
          have h : dx 1 0 + dy 1 0 + dy 0 1 + (dx 0 1 + (dx 0 1) ^ 2) = 0 := by
            simpa [single] using congrFun (congrFun e2 0) 2
          rw [hx01, hy10, zero_pow (by omega : 2 ≠ 0), add_zero, add_zero, add_zero] at h
          exact ((heq0 _ _).mp h).symm
        have hx03_as : dx 0 3 + (dx 0 3) ^ 2 = 0 := by
          simpa [single] using congrFun (congrFun e1 1) 3
        have hx03_sq : (dx 0 3) ^ 2 = dx 0 3 := by
          rcases add_sq_eq_zero_iff.mp hx03_as with h | h <;> simp [h]
        have hx03 : dx 0 3 = dx 1 0 + (dx 1 0) ^ 2 := by
          have h : dx 1 0 + (dx 1 0) ^ 2 + (dx 0 3) ^ 2 = 0 := by
            simpa [single] using congrFun (congrFun e1 0) 4
          rw [hx03_sq] at h; exact ((heq0 _ _).mp h).symm
        have hy12 : dy 1 2 = dx 1 2 + dy 0 3 := by
          have h : dx 0 3 + (dx 0 3) ^ 2 + (dy 1 0 + (dy 1 0) ^ 2) +
              (dx 1 2 + dy 0 3 + dy 1 2) = 0 := by
            simpa [single] using congrFun (congrFun e2 0) 4
          rw [hx03_as, hy10, zero_pow (by omega : 2 ≠ 0), add_zero, add_zero, zero_add] at h
          exact ((heq0 _ _).mp h).symm
        exact ⟨hx01, hy10, hy01, hx03, hy12⟩
      · rcases r with ⟨hx01, hy10, hy01, hx03, hy12⟩
        obtain ⟨p1, p3, p2⟩ := hexpand hx hy
        have hx03_as : dx 0 3 + (dx 0 3) ^ 2 = 0 := by
          rw [hx03, add_pow_char, ← pow_mul, hgf2]
          calc dx 1 0 + (dx 1 0) ^ 2 + ((dx 1 0) ^ 2 + dx 1 0)
              = (dx 1 0 + dx 1 0) + ((dx 1 0) ^ 2 + (dx 1 0) ^ 2) := by abel
            _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
        have hx03_sq : (dx 0 3) ^ 2 = dx 0 3 := by
          rcases add_sq_eq_zero_iff.mp hx03_as with h | h <;> simp [h]
        rw [p1, p2, p3]
        have hs0 : dx 1 0 + 0 + dx 1 0 = 0 := by rw [add_zero, gf2_add_self]
        have hs1 : dx 1 2 + dy 0 3 + (dx 1 2 + dy 0 3) = 0 := gf2_add_self _
        have hs2 : dx 1 0 + (dx 1 0) ^ 2 + dx 0 3 = 0 := by rw [hx03, gf2_add_self]
        refine ⟨?_, ?_, ?_⟩
        · rw [hx01, hx03_as, hx03_sq, hs2]; simp
        · rw [hx01, hy10, hy01, hx03_as, hy12, hs0, hs1]; simp
        · rw [hy10, single_zero]
    let eqv : {p : FrobAlg 2 × FrobAlg 2 // IsValidBimodPair p.1 p.2} ≃
        (Fin 5 → GaloisField 2 2) :=
      { toFun := fun ⟨⟨dx, dy⟩, _⟩ k => match k with
          | 0 => dx 1 0 | 1 => dx 1 2 | 2 => dy 0 3 | 3 => dx 1 4 | 4 => dy 1 4
        invFun := fun v =>
          ⟨⟨single 1 0 (v 0) + single 0 3 (v 0 + (v 0) ^ 2) + single 1 2 (v 1) + single 1 4 (v 3),
            single 0 1 (v 0) + single 0 3 (v 2) + single 1 2 (v 1 + v 2) + single 1 4 (v 4)⟩,
            (hvp _ _).mpr ⟨by simp [single], by simp [single],
              by simp [single], by simp [single], by simp [single],
              by simp [single], by simp [single]⟩⟩
        left_inv := fun ⟨⟨dx, dy⟩, hv⟩ => by
          obtain ⟨⟨x0, x2, x4, x11, x13⟩, ⟨y0, y2, y4, y11, y13⟩,
            hx01, hy10, hy01, hx03, hy12⟩ := (hvp dx dy).mp hv
          have hex : single 1 0 (dx 1 0) + single 0 3 (dx 1 0 + (dx 1 0) ^ 2) +
              single 1 2 (dx 1 2) + single 1 4 (dx 1 4) = dx := by
            have hd := hdec_w1 dx x0 x2 x4 x11 x13
            rw [hx01, single_zero, zero_add] at hd
            conv_rhs => rw [hd]
            rw [hx03]; abel
          have hey : single 0 1 (dx 1 0) + single 0 3 (dy 0 3) +
              single 1 2 (dx 1 2 + dy 0 3) + single 1 4 (dy 1 4) = dy := by
            have hd := hdec_w1 dy y0 y2 y4 y11 y13
            rw [hy10, hy01, hy12, single_zero, add_zero] at hd
            exact hd.symm
          exact Subtype.ext (Prod.ext hex hey)
        right_inv := fun v => by ext k; fin_cases k <;> simp [single] }
    rw [Nat.card_congr eqv, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hcardL]
    rfl
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := bimodDerivations 2)
  rw [show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card 2], hcard] at h1
  exact Nat.pow_right_injective (le_refl 2) h1.symm

/-- Complete exact formula for `dim_{𝔽₂} OuterDerivations (ZMod 2) (FrobAlg d)` (hence of first
Hochschild cohomology `HH¹(A_d)`) across every `d ≥ 1`:
`7` for `d = 1`, `5` for `d = 2`, and the exact period-`6` law
`(if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 2 else 0)` for all `d ≥ 3`. -/
theorem finrank_outerDerivations_frobAlg (d : ℕ) (hd : 1 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    Module.finrank (ZMod 2) (OuterDerivations (ZMod 2) (FrobAlg d)) =
      if d = 1 then 7
      else if d = 2 then 5
      else (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 2 else 0) := by
  classical
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hcard_finrank : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] {n : ℕ},
      Nat.card V = 2 ^ n → Module.finrank (ZMod 2) V = n := by
    intro V _ _ _ n h
    have hm := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [h, Nat.card_eq_fintype_card, ZMod.card 2] at hm
    exact Nat.pow_right_injective (by omega) hm.symm
  have hrel := finrank_outerDerivations_eq_bimod d
  have hcent := finrank_center_frobAlg d hd
  by_cases hd1 : d = 1
  · subst hd1
    have hw0 : Module.finrank (ZMod 2) (weight0Subspace 1) = 8 := by
      have htop : weight0Subspace 1 = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro w u
        simpa [frobPow_zero] using (weight_iff w 0).mpr (fun _ _ h => by omega) u
      rw [htop, finrank_top, finrank_frobAlg 1]
    have hbi : Module.finrank (ZMod 2) (bimodDerivations 1) = 10 := by
      have : Finite (bimodDerivations 1) := Finite.of_injective
        (fun D : bimodDerivations 1 => (D.1.1 : FrobAlg 1 → FrobAlg 1))
        (fun _ _ h => Subtype.ext (Subtype.ext (DFunLike.ext' h)))
      apply hcard_finrank
      rw [card_bimodDer_eq_validPairs]
      have hgf1 : ∀ u : GaloisField 2 1, u ^ 2 = u := fun u => by
        simpa [frobPow_one] using frobPow_card one_ne_zero u
      have hcardL : Nat.card (GaloisField 2 1) = 2 := GaloisField.card 2 1 one_ne_zero
      have hvp : ∀ dx dy : FrobAlg 1, IsValidBimodPair dx dy ↔
          dx 0 1 = dy 0 0 ∧ dx 1 0 = 0 ∧ dx 1 1 = 0 ∧
          dy 0 1 = 0 ∧ dy 1 0 = 0 ∧ dy 1 1 = 0 := by
        intro dx dy
        have hwt1 : ∀ a : FrobAlg 1, ∀ u : GaloisField 2 1,
            constL u * a = a * constL (u ^ 2) := fun a u => by
          simpa [frobPow_one] using (weight_iff a 1).mpr (fun _ _ h => by omega) u
        have heq0 : ∀ x y : GaloisField 2 1, x + y = 0 ↔ x = y := fun x y => by
          constructor <;> intro h
          · calc x = x + y + y := by rw [add_assoc, gf2_add_self, add_zero]
              _ = y := by rw [h, zero_add]
          · rw [h, gf2_add_self]
        have hcommX1 : ∀ a : FrobAlg 1,
            a * genX 1 + genX 1 * a = single 0 2 (a 0 1) + single 1 2 (a 1 1) := fun a => by
          conv_lhs => rw [decomp a]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [comm_single_genX, hgf1, gf2_add_self, single, trunc]
        have hcommY1 : ∀ a : FrobAlg 1,
            a * genY 1 + genY 1 * a = single 0 2 (a 1 0) + single 0 3 (a 1 1) := fun a => by
          conv_lhs => rw [decomp a]
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [comm_single_genY, hgf1, gf2_add_self, single, trunc]
        have hf1_all : ∀ (k : ℕ) (u : GaloisField 2 1), frobPow u k = u := fun k u => by
          induction k with
          | zero => exact frobPow_zero u
          | succ m ih => rw [frobPow_succ, ih, hgf1]
        have hx2e : dx * genX 1 + genX 1 * dx + yPowDer dy 3 =
            single 0 2 (dx 0 1 + dy 0 0) + single 1 2 (dx 1 1 + dy 1 0) +
            single 0 3 (dy 0 1 + dy 1 0) + single 1 3 (dy 1 1) := by
          have h2 : yPowDer dy 3 =
              single 0 2 (dy 0 0) + single 0 3 (dy 0 1) +
              (single 1 2 (dy 1 0) + single 0 3 (dy 1 0)) + single 1 3 (dy 1 1) := by
            have hf0 : ∀ u : GaloisField 2 1, ∑ s ∈ Finset.range 3, frobPow u (2 - s) = u := by
              intro u
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                hf1_all, gf2_add_self]
            have hf1 : ∀ u : GaloisField 2 1,
                ∑ s ∈ (Finset.range 3).filter (fun s => s % 2 = 1), frobPow u (2 - s) = u := by
              intro u
              have : (Finset.range 3).filter (fun s => s % 2 = 1) = {1} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
              rw [this, Finset.sum_singleton, hf1_all]
            conv_lhs => rw [decomp dy, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
            simp only [yPowDer_add, yPowDer_single0, yPowDer_single1 _ _ (by omega : 1 ≤ 3),
              show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, show 3 - 1 = 2 from rfl, hf0, hf1]
            ext i j; fin_cases i <;> fin_cases j <;> simp [single, trunc]
          rw [hcommX1 dx, h2]
          ext i j; fin_cases i <;> fin_cases j <;> simp [single]
        have hyxe : dy * genX 1 + genY 1 * dx + dx * genY 1 + genX 1 * dy + yPowDer dy 2 =
            single 0 2 (dx 1 0 + dy 0 1 + dy 1 0) +
            single 0 3 (dx 1 1 + dy 1 1) + single 1 2 (dy 1 1) := by
          have hr : dy * genX 1 + genY 1 * dx + dx * genY 1 + genX 1 * dy + yPowDer dy 2 =
              (dx * genY 1 + genY 1 * dx) + (dy * genX 1 + genX 1 * dy) +
              (dy * genY 1 + genY 1 * dy) := by
            simp only [yPowDer, pow_zero, one_mul, zero_mul, zero_add, pow_one]; abel
          rw [hr, hcommY1 dx, hcommX1 dy, hcommY1 dy]
          ext i j; fin_cases i <;> fin_cases j <;> simp [single]
        have hyme : yPowDer dy 4 = 0 := by
          have hf0 : ∀ u : GaloisField 2 1, ∑ s ∈ Finset.range 4, frobPow u (3 - s) = 0 := by
            intro u
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              hf1_all, gf2_add_self]
          conv_lhs => rw [decomp dy, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [yPowDer_add, yPowDer_single0, yPowDer_single1 _ _ (by omega : 1 ≤ 4),
            show (4 : ℕ) ≠ 0 by omega, ↓reduceIte, show 4 - 1 = 3 from rfl, hf0, trunc_zero,
            add_zero]
          ext i j; fin_cases i <;> fin_cases j <;> simp [trunc]
        simp only [IsValidBimodPair, hwt1, forall_const, true_and, hx2e, hyxe, hyme, and_true]
        constructor
        · rintro ⟨h1, h2⟩
          have e1 : dx 0 1 + dy 0 0 = 0 := by simpa [single] using congrFun (congrFun h1 0) 2
          have e2 : dx 1 1 + dy 1 0 = 0 := by simpa [single] using congrFun (congrFun h1 1) 2
          have e3 : dy 0 1 + dy 1 0 = 0 := by simpa [single] using congrFun (congrFun h1 0) 3
          have e4 : dy 1 1 = 0 := by simpa [single] using congrFun (congrFun h1 1) 3
          have e5 : dx 1 0 + dy 0 1 + dy 1 0 = 0 := by
            simpa [single] using congrFun (congrFun h2 0) 2
          have e6 : dx 1 1 + dy 1 1 = 0 := by simpa [single] using congrFun (congrFun h2 0) 3
          rw [e4, add_zero] at e6
          rw [e6, zero_add] at e2
          rw [e2, add_zero] at e3
          rw [e3, e2, add_zero, add_zero] at e5
          exact ⟨(heq0 _ _).mp e1, e5, e6, e3, e2, e4⟩
        · rintro ⟨h01, h10, h11, g01, g10, g11⟩
          simp [h01, h10, h11, g01, g10, g11, gf2_add_self]
      let eqv : {p : FrobAlg 1 × FrobAlg 1 // IsValidBimodPair p.1 p.2} ≃
          (Fin 10 → GaloisField 2 1) :=
        { toFun := fun ⟨⟨dx, dy⟩, _⟩ k => match k with
            | 0 => dy 0 0 | 1 => dx 0 0 | 2 => dx 0 2 | 3 => dx 0 3 | 4 => dx 1 2
            | 5 => dx 1 3 | 6 => dy 0 2 | 7 => dy 0 3 | 8 => dy 1 2 | 9 => dy 1 3
          invFun := fun v =>
            ⟨⟨fun i j => match i, j with
                | 0, 0 => v 1 | 0, 1 => v 0 | 0, 2 => v 2 | 0, 3 => v 3
                | 1, 2 => v 4 | 1, 3 => v 5 | _, _ => 0,
              fun i j => match i, j with
                | 0, 0 => v 0 | 0, 2 => v 6 | 0, 3 => v 7
                | 1, 2 => v 8 | 1, 3 => v 9 | _, _ => 0⟩,
              (hvp _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
          left_inv := fun ⟨⟨dx, dy⟩, hv⟩ => by
            obtain ⟨h01, h10, h11, g01, g10, g11⟩ := (hvp dx dy).mp hv
            apply Subtype.ext; refine Prod.ext ?_ ?_ <;>
              (ext i j; fin_cases i <;> fin_cases j <;> simp_all)
          right_inv := fun v => by ext k; fin_cases k <;> rfl }
      rw [Nat.card_congr eqv, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hcardL]
    simp only [↓reduceIte, show (1 : ℕ) ≤ 2 by omega] at hcent ⊢
    omega
  · by_cases hd2 : d = 2
    · subst hd2
      have hcardL : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by omega)
      have hw0 : Module.finrank (ZMod 2) (weight0Subspace 2) = 10 := by
        apply hcard_finrank
        have hmem : ∀ w : FrobAlg 2, w ∈ weight0Subspace 2 ↔
            w 0 1 = 0 ∧ w 0 3 = 0 ∧ w 1 0 = 0 ∧ w 1 2 = 0 ∧ w 1 4 = 0 := fun w => by
          change (∀ u, constL u * w = w * constL u) ↔ _
          rw [show (∀ u, constL u * w = w * constL u) ↔
            ∀ u, constL u * w = w * constL (frobPow u 0) by simp [frobPow_zero], weight_iff]
          exact ⟨fun h => ⟨h 0 1 (by simp), h 0 3 (by simp), h 1 0 (by simp),
            h 1 2 (by simp), h 1 4 (by simp)⟩,
            fun ⟨a, b, c, e, f⟩ i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
        let eqv : weight0Subspace 2 ≃ (Fin 5 → GaloisField 2 2) :=
          { toFun := fun ⟨w, _⟩ k => match k with
              | 0 => w 0 0 | 1 => w 0 2 | 2 => w 0 4 | 3 => w 1 1 | 4 => w 1 3
            invFun := fun v => ⟨fun i j => match i, j with
              | 0, 0 => v 0 | 0, 2 => v 1 | 0, 4 => v 2 | 1, 1 => v 3 | 1, 3 => v 4 | _, _ => 0,
              (hmem _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
            left_inv := fun ⟨w, hw⟩ => by
              obtain ⟨a, b, c, e, f⟩ := (hmem w).mp hw
              apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp_all
            right_inv := fun v => by ext k; fin_cases k <;> rfl }
        rw [Nat.card_congr eqv, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hcardL]
        rfl
      have hbi : Module.finrank (ZMod 2) (bimodDerivations 2) = 10 := finrank_bimodDer_two
      simp only [hd1, ↓reduceIte, le_refl] at hcent ⊢
      omega
    · have hd3 : 3 ≤ d := by omega
      have hbi := finrank_bimodDer_ge3 hd3
      have hcardL : Nat.card (GaloisField 2 d) = 2 ^ d := GaloisField.card 2 d (by omega)
      have hw0 : Module.finrank (ZMod 2) (weight0Subspace d) =
          if d = 3 then 12 else 3 * d := by
        split_ifs with h3
        · subst h3
          have : NeZero 3 := inferInstance
          apply hcard_finrank
          let eqv : weight0Subspace 3 ≃ (Fin 4 → GaloisField 2 3) :=
            { toFun := fun ⟨w, _⟩ k => match k with
                | 0 => w 0 0 | 1 => w 0 3 | 2 => w 1 2 | 3 => w 1 5
              invFun := fun v =>
                ⟨single 0 0 (v 0) + single 0 3 (v 1) + single 1 2 (v 2) + single 1 5 (v 3),
                  fun u => by
                    simpa [frobPow_zero] using (weight_iff _ 0).mpr
                      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [single]) u⟩
              left_inv := fun ⟨w, hw⟩ => by
                apply Subtype.ext
                have := weight0_decomp_ge3 (le_refl 3) hw
                simpa using this.symm
              right_inv := fun v => by ext k; fin_cases k <;> simp [single] }
          rw [Nat.card_congr eqv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, hcardL]
          rfl
        · apply hcard_finrank
          let eqv : weight0Subspace d ≃
              GaloisField 2 d × GaloisField 2 d × GaloisField 2 d :=
            { toFun := fun ⟨w, _⟩ => ⟨w 0 0, w 0 ⟨d, by omega⟩, w 1 ⟨d - 1, by omega⟩⟩
              invFun := fun ⟨u, v, z⟩ =>
                ⟨single 0 0 u + single 0 ⟨d, by omega⟩ v + single 1 ⟨d - 1, by omega⟩ z,
                  fun t => by
                    refine (weight_iff _ 0).mpr (fun i j hij => ?_) t |> fun h => by
                      simpa [frobPow_zero] using h
                    have e1 : ¬ (i = 0 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; simp at hij
                    have e2 : ¬ (i = 0 ∧ j = ⟨d, by omega⟩) := by rintro ⟨rfl, rfl⟩; simp at hij
                    have e3 : ¬ (i = 1 ∧ j = ⟨d - 1, by omega⟩) := by
                      rintro ⟨rfl, rfl⟩
                      simp [show 1 + (d - 1) = d by omega] at hij
                    simp [single, e1, e2, e3]⟩
              left_inv := fun ⟨w, hw⟩ => by
                apply Subtype.ext
                have := weight0_decomp_ge3 hd3 hw
                simpa [h3] using this.symm
              right_inv := fun ⟨u, v, z⟩ => by
                simp [single, Fin.ext_iff, show (0 : ℕ) ≠ d by omega, show d ≠ 0 by omega] }
          rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, hcardL]
          ring
      simp only [hd1, hd2, show ¬ d ≤ 2 by omega, ↓reduceIte] at hcent ⊢
      by_cases h3 : d = 3
      · subst h3
        simp only [↓reduceIte, show ¬ (2 ∣ 3) by omega, dvd_refl] at hw0 hbi hcent ⊢
        omega
      · simp only [h3, ↓reduceIte] at hw0 hcent
        split_ifs at hbi hcent ⊢ <;> omega

end FrobAlg

/-- Exact cardinality of `Ext¹_{A_d ⊗_{𝔽₂} A_dᵐᵒᵖ}(A_d, A_d)` for every `d ≥ 1`. -/
theorem natCard_hochschildExtOne_frobAlg (d : ℕ) [NeZero d] :
    letI : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
      instModuleTensorProductMop (ZMod 2) (FrobAlg d)
    let regular := ModuleCat.of (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d)
    Nat.card (CategoryTheory.Abelian.Ext regular regular 1) =
      2 ^ (if d = 1 then 7 else if d = 2 then 5
           else (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 2 else 0)) := by
  classical
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
    instModuleTensorProductMop (ZMod 2) (FrobAlg d)
  have heqv := (hochschildExtOneAddEquiv (ZMod 2) (FrobAlg d)).toEquiv
  exact (Nat.card_congr heqv).trans (by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2,
      FrobAlg.finrank_outerDerivations_frobAlg d hd])

/-- Exact period-`6` vanishing classification: for `d ≥ 1`, the first Hochschild cohomology
`Ext¹_{A_d ⊗_{𝔽₂} A_dᵐᵒᵖ}(A_d, A_d)` vanishes if and only if `1 < d` and `gcd(d, 6) = 1`. -/
theorem subsingleton_hochschildExtOne_frobAlg_iff (d : ℕ) [NeZero d] :
    (letI : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
       instModuleTensorProductMop (ZMod 2) (FrobAlg d)
     let regular := ModuleCat.of (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d)
     Subsingleton (CategoryTheory.Abelian.Ext regular regular 1)) ↔
    (1 < d ∧ Nat.Coprime d 6) := by
  classical
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
    instModuleTensorProductMop (ZMod 2) (FrobAlg d)
  refine (hochschildExtOneAddEquiv (ZMod 2) (FrobAlg d)).toEquiv.subsingleton_congr.trans ?_
  rw [← Module.finrank_zero_iff (R := ZMod 2), FrobAlg.finrank_outerDerivations_frobAlg d hd]
  have hcop : Nat.Coprime d 6 ↔ ¬ (2 ∣ d) ∧ ¬ (3 ∣ d) := by
    have h2 : Nat.Coprime d 2 ↔ ¬ (2 ∣ d) := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have h3 : Nat.Coprime d 3 ↔ ¬ (3 ∣ d) := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right, h2, h3]
  rw [hcop]
  by_cases h1 : d = 1
  · subst h1; simp
  · by_cases h2 : d = 2
    · subst h2; simp
    · simp only [h1, h2, ↓reduceIte, show 1 < d by omega, true_and]
      split_ifs <;> simp_all

/-- Complete structural profile and unique minimality of the `80`-dimensional counterexample
`A_5 = FrobAlg 5`, with `dim_{𝔽₂} A_5 = 80`, `dim_{𝔽₂} Z(A_5) = 1`,
`dim_{𝔽₂} Der_{𝔽₂}(A_5, A_5) = dim_{𝔽₂} InnDer_{𝔽₂}(A_5) = 79`, both left and right
self-injectivity, locality, non-semisimplicity, and vanishing `Ext¹_{A_5^e}(A_5, A_5)`. -/
theorem minimal_counterexample_frobAlg5 :
    IsLocalRing (FrobAlg 5) ∧
    Module.Injective (FrobAlg 5) (FrobAlg 5) ∧
    Module.Injective (FrobAlg 5)ᵐᵒᵖ (FrobAlg 5) ∧
    ¬ IsSemisimpleRing (FrobAlg 5) ∧
    Module.finrank (ZMod 2) (FrobAlg 5) = 80 ∧
    Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg 5)) = 1 ∧
    Module.finrank (ZMod 2) (innerDerivations (ZMod 2) (FrobAlg 5)) = 79 ∧
    Module.finrank (ZMod 2) (algebraDerivations (ZMod 2) (FrobAlg 5)) = 79 ∧
    (letI : Module (FrobAlg 5 ⊗[ZMod 2] (FrobAlg 5)ᵐᵒᵖ) (FrobAlg 5) :=
       instModuleTensorProductMop (ZMod 2) (FrobAlg 5)
     let regular := ModuleCat.of (FrobAlg 5 ⊗[ZMod 2] (FrobAlg 5)ᵐᵒᵖ) (FrobAlg 5)
     Subsingleton (CategoryTheory.Abelian.Ext regular regular 1)) ∧
    (∀ (d : ℕ) [NeZero d], d < 5 →
      letI : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
        instModuleTensorProductMop (ZMod 2) (FrobAlg d)
      let regular := ModuleCat.of (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d)
      Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) := by
  have hdim : Module.finrank (ZMod 2) (FrobAlg 5) = 80 := by
    rw [FrobAlg.finrank_frobAlg 5]
  have hcent : Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg 5)) = 1 := by
    have := FrobAlg.finrank_center_frobAlg 5 (by omega)
    simpa using this
  have hinn : Module.finrank (ZMod 2) (innerDerivations (ZMod 2) (FrobAlg 5)) = 79 := by
    have h := finrank_innerDerivations_add_center (ZMod 2) (FrobAlg 5)
    rw [hdim, hcent] at h; omega
  have hout : Module.finrank (ZMod 2) (OuterDerivations (ZMod 2) (FrobAlg 5)) = 0 := by
    have := FrobAlg.finrank_outerDerivations_frobAlg 5 (by omega)
    simpa using this
  have hder : Module.finrank (ZMod 2) (algebraDerivations (ZMod 2) (FrobAlg 5)) = 79 := by
    have h := Submodule.finrank_quotient_add_finrank (innerDerivations (ZMod 2) (FrobAlg 5))
    change Module.finrank (ZMod 2) (OuterDerivations (ZMod 2) (FrobAlg 5)) + _ = _ at h
    rw [hout, hinn] at h; omega
  have hsub : letI : Module (FrobAlg 5 ⊗[ZMod 2] (FrobAlg 5)ᵐᵒᵖ) (FrobAlg 5) :=
      instModuleTensorProductMop (ZMod 2) (FrobAlg 5)
      let regular := ModuleCat.of (FrobAlg 5 ⊗[ZMod 2] (FrobAlg 5)ᵐᵒᵖ) (FrobAlg 5)
      Subsingleton (CategoryTheory.Abelian.Ext regular regular 1) :=
    (subsingleton_hochschildExtOne_frobAlg_iff 5).mpr ⟨by omega, by norm_num⟩
  refine ⟨inferInstance, inferInstance, inferInstance, FrobAlg.not_isSemisimpleRing_frobAlg 5,
    hdim, hcent, hinn, hder, hsub, fun d hd0 hd5 => ?_⟩
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0.out
  let : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
    instModuleTensorProductMop (ZMod 2) (FrobAlg d)
  rw [← not_subsingleton_iff_nontrivial, subsingleton_hochschildExtOne_frobAlg_iff d]
  rintro ⟨hgt, hcop⟩
  interval_cases d
  · exact absurd (Nat.dvd_gcd (dvd_refl 2) (by omega : 2 ∣ 6)) (by rw [hcop.gcd_eq_one]; omega)
  · exact absurd (Nat.dvd_gcd (dvd_refl 3) (by omega : 3 ∣ 6)) (by rw [hcop.gcd_eq_one]; omega)
  · exact absurd (Nat.dvd_gcd (by omega : 2 ∣ 4) (by omega : 2 ∣ 6))
      (by rw [hcop.gcd_eq_one]; omega)

/-- Infinitely many pairwise non-isomorphic finite-dimensional local non-semisimple two-sided
Frobenius `𝔽₂`-algebras with vanishing first Hochschild cohomology (indexed by `n ↦ 6 n + 5`). -/
theorem infinite_family_vanishing_hochschildExtOne :
    ∃ (A : ℕ → Type) (rA : ∀ n, Ring (A n)),
      (∀ n : ℕ,
        letI : Ring (A n) := rA n
        ∃ (_ : Algebra (ZMod 2) (A n)) (_ : FiniteDimensional (ZMod 2) (A n)),
          IsLocalRing (A n) ∧
          Module.Injective (A n) (A n) ∧
          Module.Injective (A n)ᵐᵒᵖ (A n) ∧
          ¬ IsSemisimpleRing (A n) ∧
          Module.finrank (ZMod 2) (A n) = 2 * (6 * n + 5) * (6 * n + 8) ∧
          (letI : Module (A n ⊗[ZMod 2] (A n)ᵐᵒᵖ) (A n) :=
             instModuleTensorProductMop (ZMod 2) (A n)
           let regular := ModuleCat.of (A n ⊗[ZMod 2] (A n)ᵐᵒᵖ) (A n)
           Subsingleton (CategoryTheory.Abelian.Ext regular regular 1))) ∧
      (∀ m n : ℕ, m ≠ n →
        letI : Ring (A m) := rA m
        letI : Ring (A n) := rA n
        IsEmpty (A m ≃+* A n)) := by
  refine ⟨fun n => FrobAlg (6 * n + 5), fun n => inferInstance, fun n => ?_,
    fun m n hmn => ⟨fun e => ?_⟩⟩
  · have hcop : Nat.Coprime (6 * n + 5) 6 := by
      have h2 : Nat.Coprime (6 * n + 5) 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have h3 : Nat.Coprime (6 * n + 5) 3 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
      exact Nat.Coprime.mul_right h2 h3
    exact ⟨FrobAlg.instAlgebraZMod2 (6 * n + 5), FrobAlg.instFiniteDimensional (6 * n + 5),
      FrobAlg.instIsLocalRing (6 * n + 5), FrobAlg.instLeftSelfInjective (6 * n + 5),
      FrobAlg.instRightSelfInjective (6 * n + 5),
      FrobAlg.not_isSemisimpleRing_frobAlg (6 * n + 5),
      FrobAlg.finrank_frobAlg (6 * n + 5),
      (subsingleton_hochschildExtOne_frobAlg_iff (6 * n + 5)).mpr ⟨by omega, hcop⟩⟩
  · have hc1 : Nat.card (FrobAlg (6 * m + 5)) = 2 ^ (2 * (6 * m + 5) * (6 * m + 8)) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2,
        FrobAlg.finrank_frobAlg (6 * m + 5)]
    have hc2 : Nat.card (FrobAlg (6 * n + 5)) = 2 ^ (2 * (6 * n + 5) * (6 * n + 8)) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card 2,
        FrobAlg.finrank_frobAlg (6 * n + 5)]
    have heq := Nat.pow_right_injective (by omega)
      (hc1.symm.trans ((Nat.card_congr e.toEquiv).trans hc2))
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · nlinarith
    · nlinarith

end FrobAlgDef

/-! ### Section 5: Unconditional Nonvanishing for Commutative Local Non-Semisimple Algebras -/

section CommutativeNonvanishing

private lemma exists_nonzero_derivation_of_inseparable (K : Type) [Field K] :
    ∀ (n : ℕ) (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L = n → ¬ Algebra.IsSeparable K L →
      ∃ D : algebraDerivations K L, (D : L →ₗ[K] L) ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ _ hfn hnotsep
    have hbot_lt : (⊥ : IntermediateField K L) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      refine hnotsep ⟨fun x => ?_⟩
      have hx : x ∈ (⊥ : IntermediateField K L) := htop.symm ▸ IntermediateField.mem_top
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      change (minpoly K (algebraMap K L c)).Separable
      rw [minpoly.eq_X_sub_C L c]
      exact Polynomial.separable_X_sub_C
    have hex_max : ∃ E : IntermediateField K L, E < ⊤ ∧
        ∀ F : IntermediateField K L, E < F → F = ⊤ := by
      by_contra hno
      push Not at hno
      have hstep : ∀ k : ℕ, ∃ E : IntermediateField K L, E < ⊤ ∧ k ≤ Module.finrank K E := by
        intro k
        induction k with
        | zero => exact ⟨⊥, hbot_lt, Nat.zero_le _⟩
        | succ m ihm =>
          obtain ⟨E, hElt, hm⟩ := ihm
          obtain ⟨F, hEF, hFne⟩ := hno E hElt
          have hlt_fr : Module.finrank K E < Module.finrank K F := by
            have := Submodule.finrank_lt_finrank_of_lt (show E.toSubalgebra.toSubmodule <
              F.toSubalgebra.toSubmodule from hEF)
            exact this
          exact ⟨F, lt_of_le_of_ne le_top hFne, by omega⟩
      obtain ⟨E, _, hle⟩ := hstep (n + 1)
      have hbound : Module.finrank K E ≤ n :=
        hfn ▸ Submodule.finrank_le E.toSubalgebra.toSubmodule
      omega
    obtain ⟨E, hElt, hEmax⟩ := hex_max
    have hex_alpha : ∃ α : L, α ∉ E := by
      by_contra hall; push Not at hall
      exact (ne_of_lt hElt) (IntermediateField.ext fun x => ⟨fun _ => trivial, fun _ => hall x⟩)
    obtain ⟨α, hαE⟩ := hex_alpha
    have hadj : IntermediateField.adjoin E ({α} : Set L) = ⊤ := by
      have hsub : E < (IntermediateField.adjoin E ({α} : Set L)).restrictScalars K := by
        refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => hαE ?_)
        · change x ∈ IntermediateField.adjoin E ({α} : Set L)
          exact (⟨x, hx⟩ : E) |> algebraMap E (IntermediateField.adjoin E ({α} : Set L)) |>
            Subtype.property
        · have hmem : α ∈ (IntermediateField.adjoin E ({α} : Set L)).restrictScalars K :=
            IntermediateField.mem_adjoin_simple_self E α
          rwa [← heq] at hmem
      have htop := hEmax _ hsub
      exact IntermediateField.ext fun x =>
        ⟨fun _ => trivial, fun _ => by
          have : x ∈ (IntermediateField.adjoin E ({α} : Set L)).restrictScalars K :=
            htop.symm ▸ trivial
          exact this⟩
    have hint : IsIntegral E α := Algebra.IsIntegral.isIntegral α
    let pb : PowerBasis E L :=
      (IntermediateField.adjoin.powerBasis hint).map
        ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)
    have hpb_gen : pb.gen = α := by
      simp [pb, IntermediateField.adjoin.powerBasis_gen]
    let g : E[X] := minpoly E α
    have hgirr : Irreducible g := minpoly.irreducible hint
    have hsurj_aeval : Function.Surjective (Polynomial.aeval (R := E) α) := by
      intro x
      obtain ⟨p, hp⟩ := pb.exists_eq_aeval' x
      exact ⟨p, by simpa [hpb_gen] using hp.symm⟩
    have hker_aeval : ∀ p : E[X], Polynomial.aeval α p = 0 → g ∣ p :=
      fun p hp => minpoly.dvd E α hp
    by_cases hαsep : IsSeparable E α
    · have hsepEL : Algebra.IsSeparable E L := by
        have hsepAdj : Algebra.IsSeparable E (IntermediateField.adjoin E ({α} : Set L)) :=
          (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E L).mpr hαsep
        let eAdj : IntermediateField.adjoin E ({α} : Set L) ≃ₐ[E] L :=
          (IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv
        refine ⟨fun x => ?_⟩
        obtain ⟨y, rfl⟩ := eAdj.surjective x
        change (minpoly E (eAdj y)).Separable
        rw [minpoly.algEquiv_eq eAdj y]
        exact Algebra.IsSeparable.isSeparable E y
      have hnotsepE : ¬ Algebra.IsSeparable K E := fun hsepKE =>
        hnotsep (Algebra.IsSeparable.trans K E L)
      have hfrE : Module.finrank K E < n := by
        rw [← hfn]
        have hlt := Submodule.finrank_lt_finrank_of_lt (show E.toSubalgebra.toSubmodule < ⊤ by
          rw [lt_top_iff_ne_top]; intro ht
          exact (ne_of_lt hElt) (IntermediateField.ext fun x =>
            ⟨fun _ => trivial, fun _ => by
              have : x ∈ E.toSubalgebra.toSubmodule := ht.symm ▸ trivial; exact this⟩))
        rwa [finrank_top] at hlt
      obtain ⟨D₀, hD₀ne⟩ := ih (Module.finrank K E) hfrE E rfl hnotsepE
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, (D₀ : E →ₗ[K] E) x₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hD₀ne (LinearMap.ext hall)
      let δ : E →ₗ[ℤ] L :=
        { toFun := fun e => algebraMap E L ((D₀ : E →ₗ[K] E) e)
          map_add' := fun a b => by simp [map_add]
          map_smul' := fun m a => by
            change algebraMap E L ((D₀ : E →ₗ[K] E) (m • a)) =
              m • algebraMap E L ((D₀ : E →ₗ[K] E) a)
            rw [map_zsmul, map_zsmul] }
      have hδ : ∀ a b : E,
          δ (a * b) = algebraMap E L a * δ b + δ a * algebraMap E L b := fun a b => by
        simp [δ, D₀.2 a b, add_comm]
      let mapD : E[X] → L[X] := fun p => p.sum fun m c => Polynomial.monomial m (δ c)
      have haddD : ∀ p q, mapD (p + q) = mapD p + mapD q := fun p q =>
        Polynomial.sum_add_index p q (fun m c => Polynomial.monomial m (δ c))
          (fun _ => by rw [map_zero, Polynomial.monomial_zero_right])
          (fun m _ _ => by rw [map_add, map_add (Polynomial.monomial m)])
      have hmonoD : ∀ m c, mapD (Polynomial.monomial m c) = Polynomial.monomial m (δ c) :=
        fun m c => Polynomial.sum_monomial_index (n := m) c
          (fun k a => Polynomial.monomial k (δ a))
          (by rw [map_zero, Polynomial.monomial_zero_right])
      have hmulD : ∀ p q : E[X],
          mapD (p * q) = mapD p * q.map (algebraMap E L) + p.map (algebraMap E L) * mapD q := by
        intro p q
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp only [add_mul, haddD, Polynomial.map_add, hp₁, hp₂]; ring
        | monomial r a =>
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ hq₁ hq₂ => simp only [mul_add, haddD, Polynomial.map_add, hq₁, hq₂]; ring
          | monomial s b =>
            simp only [Polynomial.monomial_mul_monomial, hmonoD, Polynomial.map_monomial, hδ a b,
              map_add]; ring
      have hg'_ne : Polynomial.aeval α (Polynomial.derivative g) ≠ 0 := by
        intro h0
        have hdvd := minpoly.dvd E α h0
        have hu : IsUnit g := hαsep.isUnit_of_dvd' (dvd_refl g) hdvd
        exact hgirr.not_isUnit hu
      let w : L := -((mapD g).eval α) * (Polynomial.aeval α (Polynomial.derivative g))⁻¹
      let Dp : E[X] → L := fun p => (mapD p).eval α + w * Polynomial.aeval α p.derivative
      have hDp_add : ∀ p q, Dp (p + q) = Dp p + Dp q := fun p q => by
        simp only [Dp, haddD, Polynomial.eval_add, map_add, mul_add]
        abel
      have hDp_mul : ∀ p q,
          Dp (p * q) = Dp p * Polynomial.aeval α q + Polynomial.aeval α p * Dp q := fun p q => by
        simp only [Dp, hmulD, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.derivative_mul,
          map_add, map_mul, Polynomial.eval_map_algebraMap]
        ring
      have hDp_g : Dp g = 0 := by
        simp only [Dp, w, neg_mul, inv_mul_cancel_right₀ hg'_ne, add_neg_cancel]
      have hDp_well : ∀ p q, Polynomial.aeval α p = Polynomial.aeval α q → Dp p = Dp q := by
        intro p q hpq
        have hsub : Polynomial.aeval α (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        obtain ⟨r, hr⟩ := hker_aeval (p - q) hsub
        have h0 : Dp (p - q) = 0 := by
          rw [hr, hDp_mul, hDp_g, minpoly.aeval E α, zero_mul, zero_mul, add_zero]
        have hp : p = (p - q) + q := (sub_add_cancel p q).symm
        conv_lhs => rw [hp, hDp_add, h0, zero_add]
      let fn : L → L := fun x => Dp (hsurj_aeval x).choose
      have hfn_spec : ∀ p : E[X], fn (Polynomial.aeval α p) = Dp p := fun p =>
        hDp_well _ p (hsurj_aeval _).choose_spec
      let fL : L →ₗ[K] L :=
        { toFun := fn
          map_add' := fun x y => by
            obtain ⟨p, rfl⟩ := hsurj_aeval x
            obtain ⟨q, rfl⟩ := hsurj_aeval y
            rw [← map_add, hfn_spec, hfn_spec, hfn_spec, hDp_add]
          map_smul' := fun c x => by
            obtain ⟨p, rfl⟩ := hsurj_aeval x
            have hc : c • Polynomial.aeval α p =
                Polynomial.aeval α (Polynomial.C (algebraMap K E c) * p) := by
              rw [map_mul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
            have hDc : Dp (Polynomial.C (algebraMap K E c)) = 0 := by
              dsimp only [Dp]
              rw [Polynomial.derivative_C, map_zero, mul_zero, add_zero,
                ← Polynomial.monomial_zero_left, hmonoD, Polynomial.monomial_zero_left,
                Polynomial.eval_C]
              simp [δ, derivation_map_algebraMap K E D₀.2 c]
            rw [hc, hfn_spec, hfn_spec, hDp_mul, hDc, zero_mul, zero_add, Polynomial.aeval_C,
              ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]; rfl }
      have hleib : ∀ x y : L, fL (x * y) = fL x * y + x * fL y := fun x y => by
        obtain ⟨p, rfl⟩ := hsurj_aeval x
        obtain ⟨q, rfl⟩ := hsurj_aeval y
        change fn (Polynomial.aeval α p * Polynomial.aeval α q) =
          fn (Polynomial.aeval α p) * Polynomial.aeval α q +
            Polynomial.aeval α p * fn (Polynomial.aeval α q)
        rw [← map_mul, hfn_spec, hDp_mul, ← hfn_spec p, ← hfn_spec q]
      refine ⟨⟨fL, hleib⟩, fun h0 => ?_⟩
      have hev : fn (Polynomial.aeval α (Polynomial.C x₀)) = 0 :=
        congrArg (fun q : L →ₗ[K] L => q (Polynomial.aeval α (Polynomial.C x₀))) h0
      rw [hfn_spec] at hev
      dsimp only [Dp] at hev
      rw [Polynomial.derivative_C, map_zero, mul_zero, add_zero,
        ← Polynomial.monomial_zero_left, hmonoD, Polynomial.monomial_zero_left,
        Polynomial.eval_C] at hev
      exact hx₀ ((injective_iff_map_eq_zero (algebraMap E L)).mp
        (algebraMap E L).injective _ hev)
    · have hg' : Polynomial.derivative g = 0 := by
        by_contra hne
        have hlt : g.derivative.natDegree < g.natDegree :=
          Polynomial.natDegree_derivative_lt (ne_of_gt (minpoly.natDegree_pos hint))
        have hcop : IsCoprime g g.derivative :=
          EuclideanDomain.isCoprime_of_dvd (fun ⟨h1, _⟩ => hgirr.ne_zero h1)
            fun z hzu _ hzg hzg' => by
              obtain ⟨q, hq⟩ := hzg
              rcases hgirr.isUnit_or_isUnit hq with hz | hu
              · exact hzu hz
              · obtain ⟨u, rfl⟩ := hu
                obtain ⟨t, ht⟩ := hzg'
                have hgdvd : g ∣ g.derivative := ⟨↑u⁻¹ * t, by
                  rw [ht, hq]; simp [mul_assoc]⟩
                exact not_le_of_gt hlt (Polynomial.natDegree_le_of_dvd hgdvd hne)
        exact hαsep hcop
      let Dp : E[X] → L := fun p => Polynomial.aeval α p.derivative
      have hDp_well : ∀ p q, Polynomial.aeval α p = Polynomial.aeval α q → Dp p = Dp q := by
        intro p q hpq
        obtain ⟨r, hr⟩ := hker_aeval (p - q) (by rw [map_sub, hpq, sub_self])
        have h0 : Dp (p - q) = 0 := by
          dsimp only [Dp]
          rw [hr, Polynomial.derivative_mul, hg', zero_mul, zero_add, map_mul,
            show Polynomial.aeval α g = 0 from minpoly.aeval E α, zero_mul]
        have hp : p = (p - q) + q := (sub_add_cancel p q).symm
        change Polynomial.aeval α p.derivative = Polynomial.aeval α q.derivative
        rw [hp, Polynomial.derivative_add, map_add,
          show Polynomial.aeval α (p - q).derivative = 0 from h0, zero_add]
      let fn : L → L := fun x => Dp (hsurj_aeval x).choose
      have hfn_spec : ∀ p : E[X], fn (Polynomial.aeval α p) = Dp p := fun p =>
        hDp_well _ p (hsurj_aeval _).choose_spec
      let fL : L →ₗ[K] L :=
        { toFun := fn
          map_add' := fun x y => by
            obtain ⟨p, rfl⟩ := hsurj_aeval x
            obtain ⟨q, rfl⟩ := hsurj_aeval y
            rw [← map_add, hfn_spec, hfn_spec, hfn_spec]
            simp [Dp, Polynomial.derivative_add]
          map_smul' := fun c x => by
            obtain ⟨p, rfl⟩ := hsurj_aeval x
            have hc : c • Polynomial.aeval α p =
                Polynomial.aeval α (Polynomial.C (algebraMap K E c) * p) := by
              rw [map_mul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
            rw [hc, hfn_spec, hfn_spec]
            simp [Dp, Polynomial.derivative_mul, ← IsScalarTower.algebraMap_apply,
              Algebra.smul_def] }
      have hleib : ∀ x y : L, fL (x * y) = fL x * y + x * fL y := fun x y => by
        obtain ⟨p, rfl⟩ := hsurj_aeval x
        obtain ⟨q, rfl⟩ := hsurj_aeval y
        change fn (Polynomial.aeval α p * Polynomial.aeval α q) =
          fn (Polynomial.aeval α p) * Polynomial.aeval α q +
            Polynomial.aeval α p * fn (Polynomial.aeval α q)
        rw [← map_mul, hfn_spec, hfn_spec, hfn_spec]
        simp only [Dp, Polynomial.derivative_mul, map_add, map_mul]
      refine ⟨⟨fL, hleib⟩, fun h0 => ?_⟩
      have hev : fn (Polynomial.aeval α (Polynomial.X : E[X])) = 0 :=
        congrArg (fun q : L →ₗ[K] L => q (Polynomial.aeval α (Polynomial.X : E[X]))) h0
      rw [hfn_spec] at hev
      dsimp only [Dp] at hev
      rw [Polynomial.derivative_X, map_one] at hev
      exact one_ne_zero hev

private lemma polynomial_taylor_mod_sq {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (f : K[X]) (a h : A) :
    ∃ q : A, Polynomial.aeval (a + h) f =
      Polynomial.aeval a f + Polynomial.aeval a f.derivative * h + h ^ 2 * q := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add f₁ f₂ hf₁ hf₂ =>
    obtain ⟨q₁, hq₁⟩ := hf₁
    obtain ⟨q₂, hq₂⟩ := hf₂
    exact ⟨q₁ + q₂, by simp only [map_add, hq₁, hq₂]; ring⟩
  | monomial n c ih =>
    have hpow : ∀ m : ℕ, ∃ q : A,
        (a + h) ^ (m + 1) = a ^ (m + 1) + ((m + 1 : ℕ) : A) * a ^ m * h + h ^ 2 * q := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ k ihk =>
        obtain ⟨q, hq⟩ := ihk
        refine ⟨q * (a + h) + ((k + 1 : ℕ) : A) * a ^ k, ?_⟩
        rw [pow_succ (a + h) (k + 1), hq]
        push_cast
        ring
    obtain ⟨q, hq⟩ := hpow n
    refine ⟨algebraMap K A c * q, ?_⟩
    have hder : (Polynomial.C c * Polynomial.X ^ (n + 1)).derivative =
        Polynomial.C c * ((n + 1 : ℕ) : K[X]) * Polynomial.X ^ n := by
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, map_mul, Polynomial.C_eq_natCast]
    rw [hder]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_natCast, hq]
    ring

/-- Unconditional commutative nonvanishing (establishing the remark in MathOverflow 257859 over
every field `K`, including imperfect fields in positive characteristic, and without even requiring
self-injectivity): every finite-dimensional commutative local non-semisimple `K`-algebra `A` has
nontrivial first Hochschild cohomology `Ext¹_{A ⊗_K Aᵐᵒᵖ}(A, A)`. -/
theorem nontrivial_hochschildExtOne_of_commRing (K A : Type) [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsLocalRing A] (hns : ¬ IsSemisimpleRing A) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    Nontrivial (CategoryTheory.Abelian.Ext regular regular 1) := by
  suffices ∃ D : algebraDerivations K A, (D : A →ₗ[K] A) ≠ 0 by
    rw [nontrivial_hochschildExtOne_iff]
    obtain ⟨D, hD⟩ := this
    have hex : ∃ a : A, (D : A →ₗ[K] A) a ≠ 0 := by
      by_contra hall; push Not at hall; exact hD (LinearMap.ext hall)
    obtain ⟨a, ha⟩ := hex
    exact ⟨D, fun w => ⟨a, by rwa [mul_comm a w, sub_self]⟩⟩
  let m : Ideal A := IsLocalRing.maximalIdeal A
  have hm_ne : m ≠ ⊥ := by
    intro hbot
    apply hns
    have hfield : IsField A :=
      ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => IsUnit.exists_right_inv (by
        by_contra hnu
        have hm0 : a ∈ m := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rw [hbot, Ideal.mem_bot] at hm0
        exact ha hm0)⟩
    let : Field A := hfield.toField
    exact inferInstance
  have hart : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have hnil : ∃ N : ℕ, m ^ N = ⊥ := by
    have hjac : (⊥ : Ideal A).jacobson = m := IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    exact ⟨N, by rwa [← hjac]⟩
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ m ^ r ≠ ⊥ ∧ m ^ (r + 1) = ⊥ := by
    obtain ⟨N, hN⟩ := hnil
    induction N with
    | zero => simp at hN
    | succ k ih =>
      by_cases hk : m ^ k = ⊥
      · exact ih hk
      · have hk1 : 1 ≤ k := by
          rcases k with _ | k'
          · rw [pow_one] at hN; exact False.elim (hm_ne hN)
          · omega
        exact ⟨k, hk1, hk, hN⟩
  obtain ⟨r, hr1, hmr_ne, hmr_succ⟩ := hex_r
  obtain ⟨z, hzm, hzne⟩ : ∃ z ∈ m ^ r, z ≠ (0 : A) := by
    by_contra hall; push Not at hall
    exact hmr_ne ((Submodule.eq_bot_iff _).mpr hall)
  have hmz : ∀ x ∈ m, x * z = 0 := fun x hx => by
    have : x * z ∈ m ^ (r + 1) := by
      rw [pow_succ']; exact Ideal.mul_mem_mul hx hzm
    rwa [hmr_succ, Ideal.mem_bot] at this
  have : Ideal.IsMaximal m := IsLocalRing.maximalIdeal.isMaximal A
  let L := A ⧸ m
  let : Field L := Ideal.Quotient.field m
  let π : A →ₐ[K] L := IsScalarTower.toAlgHom K A L
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ_ker : ∀ x : A, π x = 0 ↔ x ∈ m := fun x => Ideal.Quotient.eq_zero_iff_mem
  let ιz : L →ₗ[K] A :=
    Submodule.liftQ (m.restrictScalars K)
      { toFun := fun a => a * z
        map_add' := fun a b => add_mul a b z
        map_smul' := fun c a => smul_mul_assoc c a z }
      (fun x hx => hmz x hx)
  have hιz_apply : ∀ a : A, ιz (π a) = a * z := fun _ => rfl
  have hιz_mul : ∀ (a : A) (u : L), ιz (π a * u) = a * ιz u := fun a u => by
    obtain ⟨b, rfl⟩ := hπ_surj u
    rw [← map_mul, hιz_apply, hιz_apply, mul_assoc]
  have hιz_inj : Function.Injective ιz := by
    intro u v huv
    have h0 : ιz (u - v) = 0 := by rw [map_sub, huv, sub_self]
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨a, ha⟩ := hπ_surj (u - v)⁻¹
    have := hιz_mul a (u - v)
    rw [h0, mul_zero, ha, inv_mul_cancel₀ hsub, show (1 : L) = π 1 from rfl, hιz_apply,
      one_mul] at this
    exact hzne this
  have : FiniteDimensional K L := Module.Finite.of_surjective π.toLinearMap hπ_surj
  by_cases hsep : Algebra.IsSeparable K L
  · obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K L
    let f : K[X] := minpoly K θ
    have hsep_θ : f.Separable := Algebra.IsSeparable.isSeparable K θ
    have hf'_ne : Polynomial.aeval θ f.derivative ≠ 0 := by
      intro h0
      have hdvd := minpoly.dvd K θ h0
      exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)).not_isUnit
        (hsep_θ.isUnit_of_dvd' (dvd_refl f) hdvd)
    have haeval_π : ∀ (p : K[X]) (a : A), π (Polynomial.aeval a p) = Polynomial.aeval (π a) p :=
      fun p a => (Polynomial.aeval_algHom_apply π a p).symm
    obtain ⟨a₀, ha₀⟩ := hπ_surj θ
    have hhensel : ∀ k : ℕ, ∃ a : A, π a = θ ∧ Polynomial.aeval a f ∈ m ^ (2 ^ k) := by
      intro k
      induction k with
      | zero =>
        refine ⟨a₀, ha₀, ?_⟩
        rw [Nat.pow_zero, pow_one, ← hπ_ker, haeval_π, ha₀, minpoly.aeval K θ]
      | succ t ih =>
        obtain ⟨a, ha, hfa⟩ := ih
        have hfu : IsUnit (Polynomial.aeval a f.derivative) := by
          rw [← IsLocalRing.notMem_maximalIdeal]
          change Polynomial.aeval a f.derivative ∉ m
          rw [← hπ_ker, haeval_π, ha]
          exact hf'_ne
        obtain ⟨u, hu⟩ := hfu
        let h : A := -(Polynomial.aeval a f * ↑u⁻¹)
        have hhm : h ∈ m ^ (2 ^ t) := (m ^ (2 ^ t)).neg_mem (Ideal.mul_mem_right _ _ hfa)
        obtain ⟨q, hq⟩ := polynomial_taylor_mod_sq f a h
        refine ⟨a + h, ?_, ?_⟩
        · have hhm1 : h ∈ m := Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos t)) hhm
          rw [map_add, ha, (hπ_ker h).mpr hhm1, add_zero]
        · have hlin : Polynomial.aeval a f + Polynomial.aeval a f.derivative * h = 0 := by
            have huv : (u : A) * ↑u⁻¹ = 1 := Units.mul_inv u
            calc Polynomial.aeval a f + Polynomial.aeval a f.derivative * h
                = Polynomial.aeval a f - Polynomial.aeval a f * ((u : A) * ↑u⁻¹) := by
                  simp only [h, ← hu]; ring
              _ = 0 := by rw [huv, mul_one, sub_self]
          rw [hq, hlin, zero_add, show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by ring, pow_add, sq]
          exact Ideal.mul_mem_right q _ (Ideal.mul_mem_mul hhm hhm)
    obtain ⟨α, hπα, hfα_mem⟩ := hhensel (r + 1)
    have hfα : Polynomial.aeval α f = 0 := by
      have hle : r + 1 ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_two_pow_self)
      have hmem : Polynomial.aeval α f ∈ m ^ (r + 1) := Ideal.pow_le_pow_right hle hfα_mem
      rwa [hmr_succ, Ideal.mem_bot] at hmem
    let pb : PowerBasis K L :=
      (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral θ)).map
        ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
    have hpb_gen : pb.gen = θ := by simp [pb, IntermediateField.adjoin.powerBasis_gen]
    let σ : L →ₐ[K] A := pb.lift α (by rwa [hpb_gen])
    have hπσ : ∀ u : L, π (σ u) = u := by
      have heq : π.comp σ = AlgHom.id K L := pb.algHom_ext (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, hpb_gen]
        have hlg : σ pb.gen = α := PowerBasis.lift_gen pb α (by rwa [hpb_gen])
        rw [hpb_gen] at hlg; rw [hlg, hπα])
      exact fun u => congrArg (fun g : L →ₐ[K] L => g u) heq
    have hsub_m : ∀ a : A, a - σ (π a) ∈ m := fun a => by
      rw [← hπ_ker, map_sub, hπσ, sub_self]
    have hm2_lt : m ^ 2 < m := by
      refine lt_of_le_of_ne (Ideal.pow_le_self (by omega)) fun heq => hm_ne ?_
      have hpow : ∀ k : ℕ, m ^ (k + 1) = m := fun k => by
        induction k with
        | zero => exact pow_one m
        | succ t ih => rw [pow_succ, ih, ← sq, heq]
      rw [← hpow r, hmr_succ]
    obtain ⟨y, hym, hynot2⟩ : ∃ y ∈ m, y ∉ m ^ 2 := by
      by_contra hall; push Not at hall
      exact (ne_of_lt hm2_lt) (le_antisymm (Ideal.pow_le_self (by omega)) hall)
    let : Module L A := Module.compHom A σ.toRingHom
    let mL : Submodule L A :=
      { carrier := m
        zero_mem' := m.zero_mem
        add_mem' := m.add_mem
        smul_mem' := fun u x hx => m.mul_mem_left (σ u) hx }
    let m2L : Submodule L mL :=
      { carrier := {x : mL | x.1 ∈ m ^ 2}
        zero_mem' := (m ^ 2).zero_mem
        add_mem' := fun ha hb => (m ^ 2).add_mem ha hb
        smul_mem' := fun u x hx => (m ^ 2).mul_mem_left (σ u) hx }
    let ybar : mL ⧸ m2L := Submodule.Quotient.mk ⟨y, hym⟩
    have hybar_ne : ybar ≠ 0 := fun h0 => hynot2 ((Submodule.Quotient.mk_eq_zero m2L).mp h0)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (L ∙ ybar)
    let pQ : (mL ⧸ m2L) →ₗ[L] (L ∙ ybar) := Submodule.projectionOnto _ Q hQ
    let eSpan : L ≃ₗ[L] (L ∙ ybar) := LinearEquiv.toSpanNonzeroSingleton L (mL ⧸ m2L) ybar hybar_ne
    let φ : (mL ⧸ m2L) →ₗ[L] L := eSpan.symm.toLinearMap.comp pQ
    have hφy : φ ybar = 1 := by
      have hp : pQ ybar = eSpan 1 := by
        simpa [pQ, eSpan] using
          Submodule.projectionOnto_apply_left hQ ⟨ybar, Submodule.mem_span_singleton_self ybar⟩
      simp [φ, hp]
    let qmap : A → mL ⧸ m2L := fun a => Submodule.Quotient.mk ⟨a - σ (π a), hsub_m a⟩
    let fn : A → A := fun a => ιz (φ (qmap a))
    have hfn_add : ∀ a b : A, fn (a + b) = fn a + fn b := fun a b => by
      have hq : qmap (a + b) = qmap a + qmap b := by
        dsimp only [qmap]
        rw [← Submodule.Quotient.mk_add]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change (a + b) - σ (π (a + b)) = (a - σ (π a)) + (b - σ (π b))
        simp only [map_add]; ring
      simp only [fn, hq, map_add]
    have hfn_smul : ∀ (c : K) (a : A), fn (c • a) = c • fn a := fun c a => by
      have hq : qmap (c • a) = (algebraMap K L c) • qmap a := by
        dsimp only [qmap]
        rw [← Submodule.Quotient.mk_smul]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change c • a - σ (π (c • a)) = σ (algebraMap K L c) * (a - σ (π a))
        simp only [map_smul, AlgHom.commutes, ← Algebra.smul_def, mul_sub]
      simp only [fn, hq, LinearMap.map_smul]
      rw [← map_smul ιz c]
      congr 1
      exact algebraMap_smul L c (φ (qmap a))
    have hfn_mul : ∀ a b : A, fn (a * b) = fn a * b + a * fn b := fun a b => by
      have hq : qmap (a * b) = π b • qmap a + π a • qmap b := by
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        change (a * b - σ (π (a * b))) -
          (σ (π b) * (a - σ (π a)) + σ (π a) * (b - σ (π b))) ∈ m ^ 2
        have hid : (a * b - σ (π (a * b))) -
            (σ (π b) * (a - σ (π a)) + σ (π a) * (b - σ (π b))) =
            (a - σ (π a)) * (b - σ (π b)) := by
          simp only [map_mul]; ring
        rw [hid, sq]
        exact Ideal.mul_mem_mul (hsub_m a) (hsub_m b)
      simp only [fn, hq, map_add, LinearMap.map_smul, smul_eq_mul, hιz_mul, mul_comm (fn a) b]
    refine ⟨⟨⟨⟨fn, hfn_add⟩, hfn_smul⟩, hfn_mul⟩, fun h0 => ?_⟩
    have hev := congrArg (fun g : A →ₗ[K] A => g y) h0
    change ιz (φ (qmap y)) = 0 at hev
    have hqy : qmap y = ybar := by
      simp only [qmap, ybar, (hπ_ker y).mpr hym, map_zero, sub_zero]
    rw [hqy, hφy] at hev
    exact one_ne_zero (hιz_inj (hev.trans (map_zero ιz).symm))
  · obtain ⟨δ, hδne⟩ := exists_nonzero_derivation_of_inseparable K (Module.finrank K L) L rfl hsep
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : L, (δ : L →ₗ[K] L) u₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hδne (LinearMap.ext hall)
    obtain ⟨a₀, rfl⟩ := hπ_surj u₀
    let fA : A →ₗ[K] A := ιz.comp ((δ : L →ₗ[K] L).comp π.toLinearMap)
    have hleib : ∀ a b : A, fA (a * b) = fA a * b + a * fA b := fun a b => by
      change ιz ((δ : L →ₗ[K] L) (π a * π b)) =
        ιz ((δ : L →ₗ[K] L) (π a)) * b + a * ιz ((δ : L →ₗ[K] L) (π b))
      rw [δ.2, map_add, mul_comm ((δ : L →ₗ[K] L) (π a)) (π b), hιz_mul, hιz_mul,
        mul_comm _ b]
    refine ⟨⟨fA, hleib⟩, fun h0 => ?_⟩
    have hev := congrArg (fun g : A →ₗ[K] A => g a₀) h0
    exact hu₀ (hιz_inj (hev.trans (map_zero ιz).symm))

end CommutativeNonvanishing

/-! ### Section 6: Unconditional Nonvanishing for Truncated Skew-Polynomial Local Frobenius
Algebras -/

section TruncSkewPoly

/-- The truncated skew-polynomial algebra `L[x; σ] / (x^n)` (`u x = x σ(u)`) over a finite field
extension `L / K` with `σ ∈ Aut_K(L)`. -/
def TruncSkewPoly (K L : Type) [Field K] [Field L] [Algebra K L] (_σ : L ≃ₐ[K] L) (n : ℕ) :
    Type :=
  Fin n → L

namespace TruncSkewPoly

variable {K L : Type} [iK : Field K] [iL : Field L] [iA : Algebra K L] {σ : L ≃ₐ[K] L} {n : ℕ}

instance instAddCommGroup (σ : L ≃ₐ[K] L) (n : ℕ) :
    AddCommGroup (TruncSkewPoly K L σ n) :=
  Pi.addCommGroup

def iterAut (σ : L ≃ₐ[K] L) : ℕ → (L →ₐ[K] L)
  | 0 => AlgHom.id K L
  | k + 1 => σ.toAlgHom.comp (iterAut σ k)

private lemma iterAut_add (σ : L ≃ₐ[K] L) (a b : ℕ) (u : L) :
    iterAut σ b (iterAut σ a u) = iterAut σ (a + b) u := by
  induction b with
  | zero => rfl
  | succ k ih => change σ (iterAut σ k (iterAut σ a u)) = σ (iterAut σ (a + k) u); rw [ih]

private lemma iterAut_surjective (σ : L ≃ₐ[K] L) (k : ℕ) : Function.Surjective (iterAut σ k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ m ih => exact σ.surjective.comp ih

def skewMul (σ : L ≃ₐ[K] L) [NeZero n] (a b : TruncSkewPoly K L σ n) :
    TruncSkewPoly K L σ n :=
  fun k => ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.1 + p.2.1 = k.1),
    iterAut σ p.2.1 (a p.1) * b p.2

def skewOne (K L : Type) [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (n : ℕ)
    [NeZero n] : TruncSkewPoly K L σ n :=
  fun k => if k = 0 then 1 else 0

lemma skewMul_assoc [NeZero n] (a b c : TruncSkewPoly K L σ n) :
    skewMul σ (skewMul σ a b) c = skewMul σ a (skewMul σ b c) := by
  funext k
  simp only [skewMul, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, iterAut_add, mul_assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x hx => ⟨(x.2.1, ⟨x.2.2.1 + x.1.2.1, by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have := k.2; omega⟩), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, r⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨by rw [← add_assoc, hx.2, hx.1], trivial⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    rcases x₁ with ⟨⟨p₁, r₁⟩, ⟨i₁, j₁⟩⟩
    rcases x₂ with ⟨⟨p₂, r₂⟩, ⟨i₂, j₂⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases h with ⟨⟨hi, _⟩, hpair⟩
    have hjr : j₁ = j₂ ∧ r₁ = r₂ := by
      have := eq_of_heq hpair; exact Prod.mk.inj this
    have hi' : i₁ = i₂ := Fin.ext hi
    subst hi'
    rcases hjr with ⟨rfl, rfl⟩
    have hp : p₁ = p₂ := Fin.ext (by omega)
    subst hp; rfl
  · rintro ⟨⟨i, q⟩, ⟨j, r⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨⟨(⟨i.1 + j.1, by have := k.2; omega⟩, r), (i, j)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [add_assoc, hy.2, hy.1], trivial⟩
    · have hq : (⟨j.1 + r.1, by have := k.2; omega⟩ : Fin n) = q := Fin.ext hy.2
      congr 1
      exact Prod.ext rfl hq
  · intro x _; simp

lemma skewMul_one_left [NeZero n] (a : TruncSkewPoly K L σ n) :
    skewMul σ (skewOne K L σ n) a = a := by
  funext k
  simp only [skewMul, skewOne]
  rw [Finset.sum_eq_single (0, k)]
  · simp
  · intro p hp hne
    have h1 := (Finset.mem_filter.mp hp).2
    have hp0 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (Fin.ext (by rw [h0] at h1; simpa using h1)))
    simp [hp0]
  · simp

lemma skewMul_one_right [NeZero n] (a : TruncSkewPoly K L σ n) :
    skewMul σ a (skewOne K L σ n) = a := by
  funext k
  simp only [skewMul, skewOne]
  rw [Finset.sum_eq_single (k, 0)]
  · simp [iterAut]
  · intro p hp hne
    have h1 := (Finset.mem_filter.mp hp).2
    have hp0 : p.2 ≠ 0 := fun h0 => hne (Prod.ext (Fin.ext (by rw [h0] at h1; simpa using h1)) h0)
    simp [hp0]
  · simp

lemma skewMul_zero_left [NeZero n] (a : TruncSkewPoly K L σ n) : skewMul σ 0 a = 0 := by
  funext k; simp [skewMul, show ∀ i, (0 : TruncSkewPoly K L σ n) i = 0 from fun _ => rfl]

lemma skewMul_zero_right [NeZero n] (a : TruncSkewPoly K L σ n) : skewMul σ a 0 = 0 := by
  funext k; simp [skewMul, show ∀ i, (0 : TruncSkewPoly K L σ n) i = 0 from fun _ => rfl]

lemma skewMul_add_left [NeZero n] (a b c : TruncSkewPoly K L σ n) :
    skewMul σ (a + b) c = skewMul σ a c + skewMul σ b c := by
  funext k
  change _ = skewMul σ a c k + skewMul σ b c k
  simp [skewMul, show ∀ i, (a + b) i = a i + b i from fun _ => rfl, add_mul,
    Finset.sum_add_distrib]

lemma skewMul_add_right [NeZero n] (a b c : TruncSkewPoly K L σ n) :
    skewMul σ a (b + c) = skewMul σ a b + skewMul σ a c := by
  funext k
  change _ = skewMul σ a b k + skewMul σ a c k
  simp [skewMul, show ∀ i, (b + c) i = b i + c i from fun _ => rfl, mul_add,
    Finset.sum_add_distrib]

/-- Natural-number cast into the degree-`0` component of `TruncSkewPoly K L σ n`. -/
def skewNatCast (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) : TruncSkewPoly K L σ n :=
  fun k => if k = 0 then (m : L) else 0

/-- Integer cast into the degree-`0` component of `TruncSkewPoly K L σ n`. -/
def skewIntCast (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℤ) : TruncSkewPoly K L σ n :=
  fun k => if k = 0 then (m : L) else 0

lemma skew_natCast_zero (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    skewNatCast σ n 0 = 0 := by
  funext k; change (if k = 0 then ((0 : ℕ) : L) else 0) = 0; simp

lemma skew_natCast_succ (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) :
    skewNatCast σ n (m + 1) = skewNatCast σ n m + skewOne K L σ n := by
  funext k
  change (if k = 0 then ((m + 1 : ℕ) : L) else 0) =
    (if k = 0 then (m : L) else 0) + (if k = 0 then 1 else 0)
  split_ifs <;> simp

lemma skew_intCast_ofNat (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) :
    skewIntCast σ n (m : ℤ) = skewNatCast σ n m := by
  funext k; simp [skewIntCast, skewNatCast]

lemma skew_intCast_negSucc (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) :
    skewIntCast σ n (Int.negSucc m) = -skewNatCast σ n (m + 1) := by
  funext k
  change (if k = 0 then (Int.negSucc m : L) else 0) = -(if k = 0 then ((m + 1 : ℕ) : L) else 0)
  split_ifs <;> simp [Int.cast_negSucc]

instance instRing (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] : Ring (TruncSkewPoly K L σ n) where
  __ := instAddCommGroup σ n
  mul := skewMul σ
  one := skewOne K L σ n
  one_mul := skewMul_one_left
  mul_one := skewMul_one_right
  zero_mul := skewMul_zero_left
  mul_zero := skewMul_zero_right
  left_distrib := skewMul_add_right
  right_distrib := skewMul_add_left
  mul_assoc := skewMul_assoc
  natCast := skewNatCast σ n
  natCast_zero := skew_natCast_zero σ n
  natCast_succ := skew_natCast_succ σ n
  intCast := skewIntCast σ n
  intCast_ofNat := skew_intCast_ofNat σ n
  intCast_negSucc := skew_intCast_negSucc σ n

lemma skew_nontrivial (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    Nontrivial (TruncSkewPoly K L σ n) :=
  ⟨⟨1, 0, fun h => by
    have h10 : (1 : TruncSkewPoly K L σ n) 0 = (1 : L) :=
      @if_pos ((0 : Fin n) = 0) _ rfl L 1 0
    exact one_ne_zero (h10.symm.trans (congrFun h 0))⟩⟩

instance instNontrivial (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    Nontrivial (TruncSkewPoly K L σ n) :=
  skew_nontrivial σ n

lemma skewRingHom_one [NeZero n] :
    (fun k : Fin n => if k = 0 then algebraMap K L 1 else 0 : TruncSkewPoly K L σ n) =
      skewOne K L σ n := by
  funext k; simp [skewOne]

lemma skewRingHom_zero [NeZero n] :
    (fun k : Fin n => if k = 0 then algebraMap K L 0 else 0 : TruncSkewPoly K L σ n) = 0 := by
  funext k; change _ = (0 : L); simp

lemma skewRingHom_add [NeZero n] (c₁ c₂ : K) :
    (fun k : Fin n => if k = 0 then algebraMap K L (c₁ + c₂) else 0 : TruncSkewPoly K L σ n) =
      (fun k : Fin n => if k = 0 then algebraMap K L c₁ else 0 : TruncSkewPoly K L σ n) +
        (fun k : Fin n => if k = 0 then algebraMap K L c₂ else 0 : TruncSkewPoly K L σ n) := by
  funext k
  change (if k = 0 then algebraMap K L (c₁ + c₂) else 0) =
    (if k = 0 then algebraMap K L c₁ else 0) + (if k = 0 then algebraMap K L c₂ else 0)
  split_ifs <;> simp [map_add]

lemma skewRingHom_mul [NeZero n] (c₁ c₂ : K) :
    (fun k : Fin n => if k = 0 then algebraMap K L (c₁ * c₂) else 0 : TruncSkewPoly K L σ n) =
      skewMul σ (fun k => if k = 0 then algebraMap K L c₁ else 0)
        (fun k => if k = 0 then algebraMap K L c₂ else 0) := by
  funext k
  simp only [skewMul]
  by_cases hk : k = 0
  · subst hk
    rw [Finset.sum_eq_single (0, 0)]
    · simp [iterAut, map_mul]
    · intro p _ hne
      by_cases h1 : p.1 = 0
      · have h2 : p.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · simp
  · rw [if_neg hk]; symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hs := (Finset.mem_filter.mp hp).2
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hk (Fin.ext (by simp [h1, h2] at hs; exact hs.symm))
      simp [h2]
    · simp [h1]

/-- Canonical `K`-algebra map `K →+* TruncSkewPoly K L σ n`. -/
def skewRingHom (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] : K →+* TruncSkewPoly K L σ n where
  toFun c k := if k = 0 then algebraMap K L c else 0
  map_one' := skewRingHom_one
  map_mul' := skewRingHom_mul
  map_zero' := skewRingHom_zero
  map_add' := skewRingHom_add

lemma skewRingHom_commutes (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (c : K)
    (a : TruncSkewPoly K L σ n) :
    skewRingHom σ n c * a = a * skewRingHom σ n c := by
  have hrh : ∀ t : Fin n, skewRingHom σ n c t = if t = 0 then algebraMap K L c else 0 :=
    fun _ => rfl
  funext k
  change skewMul σ (skewRingHom σ n c) a k = skewMul σ a (skewRingHom σ n c) k
  have h1 : skewMul σ (skewRingHom σ n c) a k = c • a k := by
    simp only [skewMul]
    rw [Finset.sum_eq_single (0, k)]
    · rw [hrh, if_pos rfl, AlgHom.commutes (iterAut σ k.1) c, Algebra.smul_def]
    · intro p hp hne
      have hs := (Finset.mem_filter.mp hp).2
      have hp0 : p.1 ≠ 0 := fun h => hne (Prod.ext h (Fin.ext (by rw [h] at hs; simpa using hs)))
      rw [hrh, if_neg hp0, map_zero, zero_mul]
    · simp
  have h2 : skewMul σ a (skewRingHom σ n c) k = c • a k := by
    simp only [skewMul]
    rw [Finset.sum_eq_single (k, 0)]
    · rw [hrh, if_pos rfl, show iterAut σ (0 : Fin n).1 (a k) = a k from rfl,
        ← Algebra.commutes, Algebra.smul_def]
    · intro p hp hne
      have hs := (Finset.mem_filter.mp hp).2
      have hp0 : p.2 ≠ 0 := fun h => hne (Prod.ext (Fin.ext (by rw [h] at hs; simpa using hs)) h)
      rw [hrh, if_neg hp0, mul_zero]
    · simp
  rw [h1, h2]

lemma skewRingHom_smul_def (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (c : K)
    (a : TruncSkewPoly K L σ n) :
    (fun k : Fin n => c • a k : TruncSkewPoly K L σ n) = skewRingHom σ n c * a := by
  have hrh : ∀ t : Fin n, skewRingHom σ n c t = if t = 0 then algebraMap K L c else 0 :=
    fun _ => rfl
  funext k
  change c • a k = skewMul σ (skewRingHom σ n c) a k
  simp only [skewMul]
  rw [Finset.sum_eq_single (0, k)]
  · rw [hrh, if_pos rfl, AlgHom.commutes (iterAut σ k.1) c, Algebra.smul_def]
  · intro p hp hne
    have hs := (Finset.mem_filter.mp hp).2
    have hp0 : p.1 ≠ 0 := fun h => hne (Prod.ext h (Fin.ext (by rw [h] at hs; simpa using hs)))
    rw [hrh, if_neg hp0, map_zero, zero_mul]
  · simp

instance instAlgebra (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    Algebra K (TruncSkewPoly K L σ n) where
  smul c a k := c • a k
  algebraMap := skewRingHom σ n
  commutes' := skewRingHom_commutes σ n
  smul_def' := skewRingHom_smul_def σ n

instance instFiniteDimensional [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    FiniteDimensional K (TruncSkewPoly K L σ n) :=
  LinearEquiv.finiteDimensional (V₂ := TruncSkewPoly K L σ n)
    ({ toFun := fun f : Fin n → L => (f : TruncSkewPoly K L σ n)
       invFun := fun f => f
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : (Fin n → L) ≃ₗ[K] TruncSkewPoly K L σ n)

end TruncSkewPoly

/-- Unconditional one-generator skew-polynomial nonvanishing: for every field `K`, every
finite-dimensional field extension `L / K`, every `σ ∈ Aut_K(L)`, and every `n ≥ 2`, the
truncated skew-polynomial algebra `B = L[x; σ] / (x^n)` is a finite-dimensional local
non-semisimple two-sided Frobenius (left and right self-injective) `K`-algebra with nontrivial
first Hochschild cohomology `Ext¹_{B ⊗_K Bᵐᵒᵖ}(B, B)` (proving that two radical generators in
`FrobAlg d` are strictly necessary). -/
theorem nontrivial_hochschildExtOne_truncSkewPoly (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    let B := TruncSkewPoly K L σ n
    IsLocalRing B ∧
    Module.Injective B B ∧
    Module.Injective Bᵐᵒᵖ B ∧
    ¬ IsSemisimpleRing B ∧
    (letI : Module (B ⊗[K] Bᵐᵒᵖ) B := instModuleTensorProductMop K B
     let regular := ModuleCat.of (B ⊗[K] Bᵐᵒᵖ) B
     Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) := by
  let B := TruncSkewPoly K L σ n
  have h0v : ((0 : Fin n) : ℕ) = 0 := Fin.val_zero n
  have hmul0 : ∀ a b : B, (a * b) 0 = a 0 * b 0 := fun a b => by
    change TruncSkewPoly.skewMul σ a b 0 = a 0 * b 0
    simp only [TruncSkewPoly.skewMul]
    rw [Finset.sum_eq_single (0, 0)]
    · simp [TruncSkewPoly.iterAut]
    · intro p hp hne
      have h := (Finset.mem_filter.mp hp).2
      rw [h0v] at h
      exact False.elim (hne (Prod.ext (Fin.ext (by rw [h0v]; omega))
        (Fin.ext (by rw [h0v]; omega))))
    · simp
  have hnil : ∀ a : B, a 0 = 0 → a ^ n = 0 := fun a ha => by
    have hpow : ∀ k : ℕ, ∀ j : Fin n, j.1 < k → (a ^ k) j = 0 := fun k => by
      induction k with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        rw [pow_succ]
        change TruncSkewPoly.skewMul σ (a ^ m) a j = 0
        refine Finset.sum_eq_zero fun p hp => ?_
        have hs := (Finset.mem_filter.mp hp).2
        by_cases h1 : p.1.1 < m
        · simp [ih p.1 h1]
        · have h2 : p.2 = 0 := Fin.ext (by rw [h0v]; omega)
          simp [h2, ha]
    funext j; exact hpow n j j.2
  have hunit : ∀ a : B, IsUnit a ↔ a 0 ≠ 0 := fun a => by
    constructor
    · rintro ⟨u, rfl⟩ h0
      have h1 : ((u : B) * ↑u⁻¹) 0 = 0 := by rw [hmul0, h0, zero_mul]
      rw [Units.mul_inv] at h1
      have h10 : (1 : B) 0 = (1 : L) := @if_pos ((0 : Fin n) = 0) _ rfl L 1 0
      exact one_ne_zero (h10.symm.trans h1)
    · intro hne
      let mkC : L → B := fun u k => if k = 0 then u else 0
      let cinv : B := mkC (a 0)⁻¹
      let c0 : B := mkC (a 0)
      have hmul_const : ∀ u v : L, mkC u * mkC v = mkC (u * v) := fun u v => by
        funext k
        change TruncSkewPoly.skewMul σ (mkC u) (mkC v) k = mkC (u * v) k
        simp only [TruncSkewPoly.skewMul, mkC]
        by_cases hk : k = 0
        · subst hk
          rw [Finset.sum_eq_single (0, 0)]
          · simp [TruncSkewPoly.iterAut]
          · intro p _ hne'
            by_cases h1 : p.1 = 0
            · have h2 : p.2 ≠ 0 := fun h2 => hne' (Prod.ext h1 h2)
              simp [h2]
            · simp [h1]
          · simp
        · rw [if_neg hk]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hs := (Finset.mem_filter.mp hp).2
          by_cases h1 : p.1 = 0
          · have h2 : p.2 ≠ 0 := fun h2 => hk (Fin.ext (by rw [h1, h2, h0v] at hs; exact hs.symm))
            simp [h2]
          · simp [h1]
      have hmk1 : mkC 1 = (1 : B) := rfl
      have hcc : c0 * cinv = 1 ∧ cinv * c0 = 1 :=
        ⟨(hmul_const _ _).trans (by rw [mul_inv_cancel₀ hne, hmk1]),
         (hmul_const _ _).trans (by rw [inv_mul_cancel₀ hne, hmk1])⟩
      have hb0 : (1 - a * cinv) 0 = 0 := by
        change (1 : L) - (a * cinv) 0 = 0
        rw [hmul0]; simp [cinv, mkC, mul_inv_cancel₀ hne]
      have hbu : IsUnit (a * cinv) := by
        have hnp : IsNilpotent (1 - a * cinv) := ⟨n, hnil _ hb0⟩
        simpa using hnp.isUnit_one_sub
      have hcu : IsUnit c0 := ⟨⟨c0, cinv, hcc.1, hcc.2⟩, rfl⟩
      have heq : a * cinv * c0 = a := by rw [mul_assoc, hcc.2, mul_one]
      exact heq ▸ hbu.mul hcu
  have hloc : IsLocalRing B := IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, hunit, not_not] at ha hb ⊢
    change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (K ∙ (1 : L))
  let e1 : K ≃ₗ[K] (K ∙ (1 : L)) := LinearEquiv.toSpanNonzeroSingleton K L 1 one_ne_zero
  let η : L →ₗ[K] K := e1.symm.toLinearMap.comp (Submodule.projectionOnto _ Q hQ)
  have hη1 : η 1 = 1 := by
    have hp : Submodule.projectionOnto _ Q hQ 1 = e1 1 := by
      simpa [e1] using
        Submodule.projectionOnto_apply_left hQ ⟨1, Submodule.mem_span_singleton_self (1 : L)⟩
    simp [η, hp]
  let top : Fin n := ⟨n - 1, by omega⟩
  let lam : B →ₗ[K] K :=
    { toFun := fun a => η (a top)
      map_add' := fun a b => map_add η (a top) (b top)
      map_smul' := fun c a => map_smul η c (a top) }
  have hnondeg : ∀ b : B, (∀ a : B, lam (a * b) = 0) → b = 0 := by
    intro b hb
    funext k
    by_contra hne
    let j : Fin n := ⟨n - 1 - k.1, by omega⟩
    obtain ⟨u, hu⟩ := TruncSkewPoly.iterAut_surjective σ k.1 (b k)⁻¹
    let a : B := fun t => if t = j then u else 0
    have hprod : (a * b) top = 1 := by
      change TruncSkewPoly.skewMul σ a b top = 1
      simp only [TruncSkewPoly.skewMul]
      rw [Finset.sum_eq_single (j, k)]
      · simp [a, hu, inv_mul_cancel₀ hne]
      · intro p hp hne'
        have hs := (Finset.mem_filter.mp hp).2
        have hpj : p.1 ≠ j := fun hj =>
          hne' (Prod.ext hj (Fin.ext (by
            have hk := k.2
            have hsum : n - 1 - k.1 + p.2.1 = n - 1 := by rw [hj] at hs; exact hs
            have hsub : n - 1 - k.1 + k.1 = n - 1 := Nat.sub_add_cancel (by omega)
            exact Nat.add_left_cancel (hsum.trans hsub.symm))))
        simp [a, hpj]
      · intro hnot
        have hmem : n - 1 - k.1 + k.1 = n - 1 := by have := k.2; omega
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    have h0 := hb a
    simp only [lam, LinearMap.coe_mk, AddHom.coe_mk, hprod, hη1] at h0
    exact one_ne_zero h0
  obtain ⟨hinjL, hinjR⟩ := selfInjective_of_frobeniusForm K B lam hnondeg
  let i1 : Fin n := ⟨1, by omega⟩
  let xgen : B := fun k => if k = i1 then 1 else 0
  have hxgen1 : xgen i1 = (1 : L) := if_pos rfl
  have hxgen0 : xgen 0 = (0 : L) := if_neg fun h => by
    have hv : (0 : ℕ) = 1 := h0v.symm.trans (congrArg Fin.val h)
    omega
  have hns : ¬ IsSemisimpleRing B :=
    not_isSemisimpleRing_of_isLocal_of_nilpotent (y := xgen)
      (fun h => one_ne_zero (hxgen1.symm.trans (congrFun h i1)))
      (fun hu => (hunit xgen).mp hu hxgen0)
  let τ : L →ₗ[K] L := LinearMap.id - σ.toAlgHom.toLinearMap
  have hτ_not_inj : ¬ Function.Injective τ := fun hinj =>
    one_ne_zero (hinj (by
      change (1 : L) - σ 1 = (0 : L) - σ 0
      rw [map_one, map_zero, sub_self, sub_self]))
  have hτ_not_surj : ¬ Function.Surjective τ :=
    mt (LinearMap.injective_iff_surjective.mpr) hτ_not_inj
  obtain ⟨c, hc⟩ : ∃ c : L, ∀ u : L, σ u - u ≠ c := by
    by_contra hall; push Not at hall
    refine hτ_not_surj fun y => ⟨- (hall y).choose, ?_⟩
    change - (hall y).choose - σ (- (hall y).choose) = y
    rw [map_neg, sub_neg_eq_add, neg_add_eq_sub]
    exact (hall y).choose_spec
  let csum : ℕ → L := fun k => ∑ r ∈ Finset.range k, TruncSkewPoly.iterAut σ r c
  have hcsum_add : ∀ i j : ℕ, csum (i + j) = TruncSkewPoly.iterAut σ j (csum i) + csum j := by
    intro i j
    conv_lhs => rw [add_comm i j]
    simp only [csum, Finset.sum_range_add, map_sum, TruncSkewPoly.iterAut_add]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [add_comm]
  let Dc : B →ₗ[K] B :=
    { toFun := fun a k => csum k.1 * a k
      map_add' := fun a b => by funext k; exact mul_add (csum k.1) (a k) (b k)
      map_smul' := fun r a => by funext k; exact mul_smul_comm r (csum k.1) (a k) }
  have hDc_leib : ∀ a b : B, Dc (a * b) = Dc a * b + a * Dc b := fun a b => by
    funext k
    change csum k.1 * TruncSkewPoly.skewMul σ a b k =
      TruncSkewPoly.skewMul σ (Dc a) b k + TruncSkewPoly.skewMul σ a (Dc b) k
    simp only [TruncSkewPoly.skewMul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hs := (Finset.mem_filter.mp hp).2
    change csum k.1 * (TruncSkewPoly.iterAut σ p.2.1 (a p.1) * b p.2) =
      TruncSkewPoly.iterAut σ p.2.1 (csum p.1.1 * a p.1) * b p.2 +
      TruncSkewPoly.iterAut σ p.2.1 (a p.1) * (csum p.2.1 * b p.2)
    rw [← hs, hcsum_add, map_mul]
    ring
  have hExt : letI : Module (B ⊗[K] Bᵐᵒᵖ) B := instModuleTensorProductMop K B
      let regular := ModuleCat.of (B ⊗[K] Bᵐᵒᵖ) B
      Nontrivial (CategoryTheory.Abelian.Ext regular regular 1) := by
    refine (nontrivial_hochschildExtOne_iff K B).mpr
      ⟨⟨Dc, hDc_leib⟩, fun w => ⟨xgen, fun heq => ?_⟩⟩
    have hev := congrFun heq i1
    have hlhs : Dc xgen i1 = c := by
      change csum 1 * xgen i1 = c
      rw [hxgen1, mul_one]
      simp [csum, TruncSkewPoly.iterAut]
    have hxw : (xgen * w) i1 = w 0 := by
      change TruncSkewPoly.skewMul σ xgen w i1 = w 0
      simp only [TruncSkewPoly.skewMul]
      rw [Finset.sum_eq_single (i1, 0)]
      · rw [hxgen1, h0v]; simp [TruncSkewPoly.iterAut]
      · intro p hp hne
        have hs := (Finset.mem_filter.mp hp).2
        have h1 : p.1 ≠ i1 := fun hi => hne (Prod.ext hi (Fin.ext (by
          have hs' : 1 + p.2.1 = 1 := by rw [hi] at hs; exact hs
          rw [h0v]; omega)))
        simp [xgen, h1]
      · simp [i1]
    have hwx : (w * xgen) i1 = σ (w 0) := by
      change TruncSkewPoly.skewMul σ w xgen i1 = σ (w 0)
      simp only [TruncSkewPoly.skewMul]
      rw [Finset.sum_eq_single (0, i1)]
      · rw [hxgen1, mul_one]; rfl
      · intro p hp hne
        have hs := (Finset.mem_filter.mp hp).2
        have h2 : p.2 ≠ i1 := fun hi => hne (Prod.ext (Fin.ext (by
          have hs' : p.1.1 + 1 = 1 := by rw [hi] at hs; exact hs
          rw [h0v]; omega)) hi)
        simp [xgen, h2]
      · simp [i1]
    change Dc xgen i1 = (xgen * w) i1 - (w * xgen) i1 at hev
    rw [hlhs, hxw, hwx] at hev
    exact hc (-w 0) (calc
      σ (-w 0) - (-w 0) = w 0 - σ (w 0) := by rw [map_neg]; ring
      _ = c := hev.symm)
  exact ⟨hloc, hinjL, hinjR, hns, hExt⟩

end TruncSkewPoly

/-! ### Section 7: Resolution of MathOverflow 257859 -/

/-- Affirmative resolution of MathOverflow 257859: there exists a finite-dimensional local
non-semisimple (both left and right) self-injective algebra `A` over a field `K` (explicitly
`K = ZMod 2` and `A = FrobAlg 5` of `𝔽₂`-dimension `80`) whose first Hochschild cohomology
`Ext¹_{A ⊗_K Aᵐᵒᵖ}(A, A)` vanishes; hence the universal nonvanishing statement fails. -/
theorem not_main :
    ¬ (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      IsLocalRing A → Module.Injective A A → ¬ IsSemisimpleRing A →
      letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
      let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
      Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) := by
  intro h
  obtain ⟨hloc, hinj, _, hns, _, _, _, _, hsub, _⟩ := minimal_counterexample_frobAlg5
  let : Module (FrobAlg 5 ⊗[ZMod 2] (FrobAlg 5)ᵐᵒᵖ) (FrobAlg 5) :=
    instModuleTensorProductMop (ZMod 2) (FrobAlg 5)
  have hnt := h (ZMod 2) (FrobAlg 5) hloc hinj hns
  exact (not_nontrivial_iff_subsingleton.mpr hsub) hnt

end Mathoverflow257859

end
