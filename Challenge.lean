module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Module.Injective
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Artinian.Ring

@[expose] public section
open scoped TensorProduct
open CategoryTheory Polynomial

namespace Mathoverflow257859
section HochschildExt1
variable (K A : Type) [Field K] [Ring A] [Algebra K A]
lemma algebraDerivations_add {f g : A →ₗ[K] A}
    (hf : ∀ a b : A, f (a * b) = f a * b + a * f b)
    (hg : ∀ a b : A, g (a * b) = g a * b + a * g b) (a b : A) :
    (f + g) (a * b) = (f + g) a * b + a * (f + g) b := by sorry
lemma algebraDerivations_zero (a b : A) :
    (0 : A →ₗ[K] A) (a * b) = (0 : A →ₗ[K] A) a * b + a * (0 : A →ₗ[K] A) b := by sorry
lemma algebraDerivations_smul (c : K) {f : A →ₗ[K] A}
    (hf : ∀ a b : A, f (a * b) = f a * b + a * f b) (a b : A) :
    (c • f) (a * b) = (c • f) a * b + a * (c • f) b := by sorry
def algebraDerivations : Submodule K (A →ₗ[K] A) where
  carrier := {f | ∀ a b : A, f (a * b) = f a * b + a * f b}
  add_mem' := algebraDerivations_add K A
  zero_mem' := algebraDerivations_zero K A
  smul_mem' := algebraDerivations_smul K A
lemma innerDerLinear_add (w : A) (a b : A) :
    (a + b) * w - w * (a + b) = (a * w - w * a) + (b * w - w * b) := by sorry
lemma innerDerLinear_smul (w : A) (c : K) (a : A) :
    (c • a) * w - w * (c • a) = c • (a * w - w * a) := by sorry
lemma innerDerLinear_leibniz (w a b : A) :
    (a * b) * w - w * (a * b) = (a * w - w * a) * b + a * (b * w - w * b) := by sorry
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
      innerDerLinear_leibniz A w₂⟩ := by sorry
lemma innerDerMap_smul (c : K) (w : A) :
    (⟨{ toFun := fun a => a * (c • w) - (c • w) * a
        map_add' := innerDerLinear_add A (c • w)
        map_smul' := innerDerLinear_smul K A (c • w) },
      innerDerLinear_leibniz A (c • w)⟩ : algebraDerivations K A) =
    c • ⟨{ toFun := fun a => a * w - w * a
           map_add' := innerDerLinear_add A w
           map_smul' := innerDerLinear_smul K A w },
          innerDerLinear_leibniz A w⟩ := by sorry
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

def innerDerivations : Submodule K (algebraDerivations K A) :=
  LinearMap.range (innerDerivationMap K A)
abbrev OuterDerivations : Type :=
  algebraDerivations K A ⧸ innerDerivations K A
lemma hochschildExtOne_exists_equiv :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    Nonempty (CategoryTheory.Abelian.Ext regular regular 1 ≃+ OuterDerivations K A) := by sorry
noncomputable def hochschildExtOneAddEquiv :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    CategoryTheory.Abelian.Ext regular regular 1 ≃+ OuterDerivations K A :=
  (hochschildExtOne_exists_equiv K A).some
theorem subsingleton_hochschildExtOne_iff :
    (letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
     let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
     Subsingleton (CategoryTheory.Abelian.Ext regular regular 1)) ↔
    (∀ D : algebraDerivations K A, ∃ w : A, ∀ a : A, (D : A →ₗ[K] A) a = a * w - w * a) := by sorry
theorem nontrivial_hochschildExtOne_iff :
    (letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
     let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
     Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) ↔
    (∃ D : algebraDerivations K A, ∀ w : A, ∃ a : A, (D : A →ₗ[K] A) a ≠ a * w - w * a) := by sorry
theorem selfInjective_of_frobeniusForm [FiniteDimensional K A] (lam : A →ₗ[K] K)
    (hnondeg : ∀ b : A, (∀ a : A, lam (a * b) = 0) → b = 0) :
    Module.Injective A A ∧ Module.Injective Aᵐᵒᵖ A := by sorry
end HochschildExt1
section GaloisField2
instance factPrimeTwo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩
noncomputable def frobPow {d : ℕ} (u : GaloisField 2 d) (m : ℕ) : GaloisField 2 d :=
  u ^ (2 ^ m)
noncomputable def frobTrace (d : ℕ) (u : GaloisField 2 d) : GaloisField 2 d :=
  ∑ r ∈ Finset.range d, frobPow u r
open scoped Classical in
lemma frobTraceZMod_map_add (d : ℕ) (u v : GaloisField 2 d) :
    (if frobTrace d (u + v) = 0 then (0 : ZMod 2) else 1) =
      (if frobTrace d u = 0 then 0 else 1) + (if frobTrace d v = 0 then 0 else 1) := by sorry
open scoped Classical in
lemma frobTraceZMod_map_smul (d : ℕ) (c : ZMod 2) (u : GaloisField 2 d) :
    (if frobTrace d (c • u) = 0 then (0 : ZMod 2) else 1) =
      c • (if frobTrace d u = 0 then (0 : ZMod 2) else 1) := by sorry
open scoped Classical in
noncomputable def frobTraceZMod (d : ℕ) : GaloisField 2 d →ₗ[ZMod 2] ZMod 2 where
  toFun u := if frobTrace d u = 0 then 0 else 1
  map_add' := frobTraceZMod_map_add d
  map_smul' := frobTraceZMod_map_smul d
end GaloisField2
section FrobAlgDef
def FrobAlg (d : ℕ) : Type :=
  Fin 2 → Fin (d + 3) → GaloisField 2 d
namespace FrobAlg
noncomputable instance instAddCommGroup (d : ℕ) : AddCommGroup (FrobAlg d) :=
  Pi.addCommGroup
instance instFinite (d : ℕ) : Finite (FrobAlg d) :=
  Pi.finite
noncomputable def single {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) (u : GaloisField 2 d) :
    FrobAlg d :=
  fun i' j' => if i' = i ∧ j' = j then u else 0
noncomputable def trunc {d : ℕ} (i : Fin 2) (j : ℕ) (u : GaloisField 2 d) : FrobAlg d :=
  if h : j < d + 3 then single i ⟨j, h⟩ u else 0
@[simp]
lemma single_zero {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) :
    single (d := d) i j 0 = 0 := by sorry
lemma single_add {d : ℕ} (i : Fin 2) (j : Fin (d + 3)) (u v : GaloisField 2 d) :
    single i j (u + v) = single i j u + single i j v := by sorry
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
lemma mulDef_zero_left {d : ℕ} (a : FrobAlg d) : mulDef 0 a = 0 := by sorry
lemma mulDef_zero_right {d : ℕ} (a : FrobAlg d) : mulDef a 0 = 0 := by sorry
lemma mulDef_add_left {d : ℕ} (a b c : FrobAlg d) :
    mulDef (a + b) c = mulDef a c + mulDef b c := by sorry
lemma mulDef_add_right {d : ℕ} (a b c : FrobAlg d) :
    mulDef a (b + c) = mulDef a b + mulDef a c := by sorry
lemma mulDef_one_left {d : ℕ} (a : FrobAlg d) : mulDef (single 0 0 1) a = a := by sorry
lemma mulDef_one_right {d : ℕ} (a : FrobAlg d) : mulDef a (single 0 0 1) = a := by sorry
lemma mulDef_assoc {d : ℕ} [hd : NeZero d] (a b c : FrobAlg d) :
    mulDef (mulDef a b) c = mulDef a (mulDef b c) := by sorry
lemma natCast_zero_single {d : ℕ} :
    single (d := d) 0 0 ((0 : ℕ) : GaloisField 2 d) = 0 := by sorry
lemma natCast_succ_single {d : ℕ} (n : ℕ) :
    single (d := d) 0 0 ((n + 1 : ℕ) : GaloisField 2 d) =
      single 0 0 (n : GaloisField 2 d) + single 0 0 1 := by sorry
lemma intCast_negSucc_single {d : ℕ} (n : ℕ) :
    single (d := d) 0 0 (Int.negSucc n : GaloisField 2 d) =
      -single 0 0 ((n + 1 : ℕ) : GaloisField 2 d) := by sorry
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
lemma zmod2RingHom_map_mul (d : ℕ) [NeZero d] (c₁ c₂ : ZMod 2) :
    single (d := d) 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) (c₁ * c₂)) =
      single 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) c₁) *
        single 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) c₂) := by sorry
noncomputable def zmod2RingHom (d : ℕ) [NeZero d] : ZMod 2 →+* FrobAlg d where
  toFun c := single 0 0 (algebraMap (ZMod 2) (GaloisField 2 d) c)
  map_one' := congrArg (single 0 0) (map_one (algebraMap (ZMod 2) (GaloisField 2 d)))
  map_mul' := zmod2RingHom_map_mul d
  map_zero' := (congrArg (single 0 0) (map_zero _)).trans (single_zero 0 0)
  map_add' c₁ c₂ := (congrArg (single 0 0) (map_add _ c₁ c₂)).trans (single_add 0 0 _ _)
lemma zmod2RingHom_commutes (d : ℕ) [NeZero d] (c : ZMod 2) (a : FrobAlg d) :
    zmod2RingHom d c * a = a * zmod2RingHom d c := by sorry
lemma zmod2RingHom_smul_def (d : ℕ) [NeZero d] (c : ZMod 2) (a : FrobAlg d) :
    (fun i j => c • a i j : FrobAlg d) = zmod2RingHom d c * a := by sorry
noncomputable instance instAlgebraZMod2 (d : ℕ) [NeZero d] : Algebra (ZMod 2) (FrobAlg d) where
  smul c a i j := c • a i j
  algebraMap := zmod2RingHom d
  commutes' := zmod2RingHom_commutes d
  smul_def' := zmod2RingHom_smul_def d
instance instFiniteDimensional (d : ℕ) [NeZero d] : FiniteDimensional (ZMod 2) (FrobAlg d) :=
  Module.Finite.of_finite
instance instNontrivial (d : ℕ) [NeZero d] : Nontrivial (FrobAlg d) :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrFun (congrFun h 0) 0)⟩⟩
noncomputable def constL {d : ℕ} (u : GaloisField 2 d) : FrobAlg d :=
  single 0 0 u
noncomputable def genX (d : ℕ) : FrobAlg d :=
  single 1 0 1
noncomputable def genY (d : ℕ) : FrobAlg d :=
  single 0 1 1
theorem defining_relations (d : ℕ) [NeZero d] :
    (∀ u : GaloisField 2 d, constL u * genX d = genX d * constL (u ^ 2)) ∧
    (∀ u : GaloisField 2 d, constL u * genY d = genY d * constL (u ^ 2)) ∧
    genY d * genX d = genX d * genY d + genY d ^ 2 ∧
    genX d ^ 2 = genY d ^ (d + 2) ∧
    genY d ^ (d + 3) = 0 := by sorry
theorem finrank_frobAlg (d : ℕ) [hd : NeZero d] :
    Module.finrank (ZMod 2) (FrobAlg d) = 2 * d * (d + 3) := by sorry
instance instIsLocalRing (d : ℕ) [NeZero d] : IsLocalRing (FrobAlg d) :=
  by sorry
theorem not_isSemisimpleRing_frobAlg (d : ℕ) [NeZero d] : ¬ IsSemisimpleRing (FrobAlg d) := by sorry
theorem jacobsonRadical_nilpotency_frobAlg (d : ℕ) [NeZero d] :
    (∀ a : FrobAlg d, ¬ IsUnit a ↔ a 0 0 = 0) ∧
    (∀ f : Fin (d + 4) → FrobAlg d, (∀ t, ¬ IsUnit (f t)) → (List.ofFn f).prod = 0) ∧
    (∃ f : Fin (d + 3) → FrobAlg d, (∀ t, ¬ IsUnit (f t)) ∧ (List.ofFn f).prod ≠ 0) := by sorry
lemma frobeniusForm_add (d : ℕ) [NeZero d] (a b : FrobAlg d) :
    frobTraceZMod d ((a + b) 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) =
      frobTraceZMod d (a 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) +
      frobTraceZMod d (b 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) := by sorry
lemma frobeniusForm_smul (d : ℕ) [NeZero d] (c : ZMod 2) (a : FrobAlg d) :
    frobTraceZMod d ((c • a) 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) =
      c • frobTraceZMod d (a 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩) := by sorry
noncomputable def frobeniusForm (d : ℕ) [NeZero d] : FrobAlg d →ₗ[ZMod 2] ZMod 2 where
  toFun a := frobTraceZMod d (a 1 ⟨d + 2, Nat.lt_succ_self (d + 2)⟩)
  map_add' := frobeniusForm_add d
  map_smul' := frobeniusForm_smul d
noncomputable def nakayamaFun {d : ℕ} (a : FrobAlg d) : FrobAlg d :=
  fun i j => frobPow (a i j) 3
lemma nakayama_zero (d : ℕ) : nakayamaFun (0 : FrobAlg d) = 0 := by sorry
lemma nakayama_add (d : ℕ) (a b : FrobAlg d) :
    nakayamaFun (a + b) = nakayamaFun a + nakayamaFun b := by sorry
lemma nakayama_mul (d : ℕ) [NeZero d] (a b : FrobAlg d) :
    nakayamaFun (a * b) = nakayamaFun a * nakayamaFun b := by sorry
lemma nakayama_one (d : ℕ) [NeZero d] : nakayamaFun (1 : FrobAlg d) = 1 := by sorry
lemma nakayama_commutes (d : ℕ) [NeZero d] (c : ZMod 2) :
    nakayamaFun (algebraMap (ZMod 2) (FrobAlg d) c) = algebraMap (ZMod 2) (FrobAlg d) c := by sorry
lemma nakayama_bijective (d : ℕ) : Function.Bijective (nakayamaFun (d := d)) := by sorry
noncomputable def nakayamaAut (d : ℕ) [NeZero d] : FrobAlg d ≃ₐ[ZMod 2] FrobAlg d :=
  AlgEquiv.ofBijective
    { toFun := nakayamaFun
      map_one' := nakayama_one d
      map_mul' := nakayama_mul d
      map_zero' := nakayama_zero d
      map_add' := nakayama_add d
      commutes' := nakayama_commutes d }
    (nakayama_bijective d)
theorem frobeniusForm_nondegenerate (d : ℕ) [hd : NeZero d] :
    ∀ b : FrobAlg d, (∀ a : FrobAlg d, frobeniusForm d (a * b) = 0) → b = 0 := by sorry
theorem frobeniusForm_nakayama_of_odd {d : ℕ} [NeZero d] (hodd : Odd d)
    (a b : FrobAlg d) :
    frobeniusForm d (a * b) = frobeniusForm d (b * nakayamaAut d a) := by sorry
theorem selfInjective_frobAlg (d : ℕ) [NeZero d] :
    Module.Injective (FrobAlg d) (FrobAlg d) ∧ Module.Injective (FrobAlg d)ᵐᵒᵖ (FrobAlg d)
    := by sorry
instance instLeftSelfInjective (d : ℕ) [NeZero d] : Module.Injective (FrobAlg d) (FrobAlg d) :=
  (selfInjective_frobAlg d).1
instance instRightSelfInjective (d : ℕ) [NeZero d] :
    Module.Injective (FrobAlg d)ᵐᵒᵖ (FrobAlg d) :=
  (selfInjective_frobAlg d).2
theorem finrank_center_frobAlg (d : ℕ) (hd : 1 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    Module.finrank (ZMod 2) (Subalgebra.center (ZMod 2) (FrobAlg d)) =
      if d ≤ 2 then 5 else if d = 3 then 4 else if 2 ∣ d then 3 else 1 := by sorry
theorem finrank_outerDerivations_frobAlg (d : ℕ) (hd : 1 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    Module.finrank (ZMod 2) (OuterDerivations (ZMod 2) (FrobAlg d)) =
      if d = 1 then 7
      else if d = 2 then 5
      else (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 2 else 0) := by sorry
end FrobAlg
theorem natCard_hochschildExtOne_frobAlg (d : ℕ) [NeZero d] :
    letI : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
      instModuleTensorProductMop (ZMod 2) (FrobAlg d)
    let regular := ModuleCat.of (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d)
    Nat.card (CategoryTheory.Abelian.Ext regular regular 1) =
      2 ^ (if d = 1 then 7 else if d = 2 then 5
           else (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 2 else 0)) := by sorry
theorem subsingleton_hochschildExtOne_frobAlg_iff (d : ℕ) [NeZero d] :
    (letI : Module (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d) :=
       instModuleTensorProductMop (ZMod 2) (FrobAlg d)
     let regular := ModuleCat.of (FrobAlg d ⊗[ZMod 2] (FrobAlg d)ᵐᵒᵖ) (FrobAlg d)
     Subsingleton (CategoryTheory.Abelian.Ext regular regular 1)) ↔
    (1 < d ∧ Nat.Coprime d 6) := by sorry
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
      Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) := by sorry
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
        IsEmpty (A m ≃+* A n)) := by sorry
end FrobAlgDef
section CommutativeNonvanishing
theorem nontrivial_hochschildExtOne_of_commRing (K A : Type) [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsLocalRing A] (hns : ¬ IsSemisimpleRing A) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    Nontrivial (CategoryTheory.Abelian.Ext regular regular 1) := by sorry
end CommutativeNonvanishing
section TruncSkewPoly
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
def skewMul (σ : L ≃ₐ[K] L) [NeZero n] (a b : TruncSkewPoly K L σ n) :
    TruncSkewPoly K L σ n :=
  fun k => ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.1 + p.2.1 = k.1),
    iterAut σ p.2.1 (a p.1) * b p.2
def skewOne (K L : Type) [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (n : ℕ)
    [NeZero n] : TruncSkewPoly K L σ n :=
  fun k => if k = 0 then 1 else 0
lemma skewMul_assoc [NeZero n] (a b c : TruncSkewPoly K L σ n) :
    skewMul σ (skewMul σ a b) c = skewMul σ a (skewMul σ b c) := by sorry
lemma skewMul_one_left [NeZero n] (a : TruncSkewPoly K L σ n) :
    skewMul σ (skewOne K L σ n) a = a := by sorry
lemma skewMul_one_right [NeZero n] (a : TruncSkewPoly K L σ n) :
    skewMul σ a (skewOne K L σ n) = a := by sorry
lemma skewMul_zero_left [NeZero n] (a : TruncSkewPoly K L σ n) : skewMul σ 0 a = 0 := by sorry
lemma skewMul_zero_right [NeZero n] (a : TruncSkewPoly K L σ n) : skewMul σ a 0 = 0 := by sorry
lemma skewMul_add_left [NeZero n] (a b c : TruncSkewPoly K L σ n) :
    skewMul σ (a + b) c = skewMul σ a c + skewMul σ b c := by sorry
lemma skewMul_add_right [NeZero n] (a b c : TruncSkewPoly K L σ n) :
    skewMul σ a (b + c) = skewMul σ a b + skewMul σ a c := by sorry
def skewNatCast (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) : TruncSkewPoly K L σ n :=
  fun k => if k = 0 then (m : L) else 0
def skewIntCast (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℤ) : TruncSkewPoly K L σ n :=
  fun k => if k = 0 then (m : L) else 0
lemma skew_natCast_zero (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    skewNatCast σ n 0 = 0 := by sorry
lemma skew_natCast_succ (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) :
    skewNatCast σ n (m + 1) = skewNatCast σ n m + skewOne K L σ n := by sorry
lemma skew_intCast_ofNat (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) :
    skewIntCast σ n (m : ℤ) = skewNatCast σ n m := by sorry
lemma skew_intCast_negSucc (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (m : ℕ) :
    skewIntCast σ n (Int.negSucc m) = -skewNatCast σ n (m + 1) := by sorry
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
    Nontrivial (TruncSkewPoly K L σ n) := by sorry
instance instNontrivial (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] :
    Nontrivial (TruncSkewPoly K L σ n) :=
  skew_nontrivial σ n
lemma skewRingHom_one [NeZero n] :
    (fun k : Fin n => if k = 0 then algebraMap K L 1 else 0 : TruncSkewPoly K L σ n) =
      skewOne K L σ n := by sorry
lemma skewRingHom_zero [NeZero n] :
    (fun k : Fin n => if k = 0 then algebraMap K L 0 else 0 : TruncSkewPoly K L σ n) = 0 := by sorry
lemma skewRingHom_add [NeZero n] (c₁ c₂ : K) :
    (fun k : Fin n => if k = 0 then algebraMap K L (c₁ + c₂) else 0 : TruncSkewPoly K L σ n) =
      (fun k : Fin n => if k = 0 then algebraMap K L c₁ else 0 : TruncSkewPoly K L σ n) +
        (fun k : Fin n => if k = 0 then algebraMap K L c₂ else 0 : TruncSkewPoly K L σ n)
    := by sorry
lemma skewRingHom_mul [NeZero n] (c₁ c₂ : K) :
    (fun k : Fin n => if k = 0 then algebraMap K L (c₁ * c₂) else 0 : TruncSkewPoly K L σ n) =
      skewMul σ (fun k => if k = 0 then algebraMap K L c₁ else 0)
        (fun k => if k = 0 then algebraMap K L c₂ else 0) := by sorry
def skewRingHom (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] : K →+* TruncSkewPoly K L σ n where
  toFun c k := if k = 0 then algebraMap K L c else 0
  map_one' := skewRingHom_one
  map_mul' := skewRingHom_mul
  map_zero' := skewRingHom_zero
  map_add' := skewRingHom_add
lemma skewRingHom_commutes (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (c : K)
    (a : TruncSkewPoly K L σ n) :
    skewRingHom σ n c * a = a * skewRingHom σ n c := by sorry
lemma skewRingHom_smul_def (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (c : K)
    (a : TruncSkewPoly K L σ n) :
    (fun k : Fin n => c • a k : TruncSkewPoly K L σ n) = skewRingHom σ n c * a := by sorry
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
theorem nontrivial_hochschildExtOne_truncSkewPoly (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    let B := TruncSkewPoly K L σ n
    IsLocalRing B ∧
    Module.Injective B B ∧
    Module.Injective Bᵐᵒᵖ B ∧
    ¬ IsSemisimpleRing B ∧
    (letI : Module (B ⊗[K] Bᵐᵒᵖ) B := instModuleTensorProductMop K B
     let regular := ModuleCat.of (B ⊗[K] Bᵐᵒᵖ) B
     Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) := by sorry
end TruncSkewPoly
theorem not_main :
    ¬ (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      IsLocalRing A → Module.Injective A A → ¬ IsSemisimpleRing A →
      letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
      let regular := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
      Nontrivial (CategoryTheory.Abelian.Ext regular regular 1)) := by sorry
end Mathoverflow257859

end
