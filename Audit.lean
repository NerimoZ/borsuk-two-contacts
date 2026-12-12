import Borsuk47

/-!
# External interface checks

The first five examples and the uniform bound deliberately spell out the ambient
space, the input quantifiers, the metric diameter, and the fibers without using
any abbreviation defined by the project. The remaining examples check the
contact hypothesis, both minima and an arbitrary family of closed patches.
This file is a client of the compiled proof. It adds no hypothesis to it.
-/

open scoped RealInnerProductSpace

example (S : Set (EuclideanSpace ℝ (Fin 8)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin 8) → Fin 47,
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.borsuk8 hb hd

example (S : Set (EuclideanSpace ℝ (Fin 4)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin 4) → Fin 7,
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.borsuk4 hb hd

example (S : Set (EuclideanSpace ℝ (Fin 5)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin 5) → Fin 11,
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.borsuk5 hb hd

example (S : Set (EuclideanSpace ℝ (Fin 6)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin 6) → Fin 19,
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.borsuk6 hb hd

example (S : Set (EuclideanSpace ℝ (Fin 7)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin 7) → Fin 35,
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.borsuk7 hb hd

example :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin 8)), Bornology.IsBounded S → 0 < Metric.diam S →
        ∃ c : EuclideanSpace ℝ (Fin 8) → Fin 47,
          ∀ i, Metric.diam {x ∈ S | c x = i} < (1 - η) * Metric.diam S :=
  Borsuk47.uniform47

example (S : Set (EuclideanSpace ℝ (Fin 8)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S)
    (a p q : EuclideanSpace ℝ (Fin 8)) (R : ℝ)
    (inside : ∀ x ∈ closure S, ‖x-a‖ ≤ R)
    (minimum : ∀ z : EuclideanSpace ℝ (Fin 8), ∀ r : ℝ,
      (∀ x ∈ closure S, ‖x-z‖ ≤ r) → R ≤ r)
    (hp : p ∈ closure S) (hq : q ∈ closure S)
    (hp' : ‖p-a‖ = R) (hq' : ‖q-a‖ = R)
    (hpq : dist p q = Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin 8) → Fin 46,
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.contact46 hb hd ⟨a,R,p,q,inside,minimum,hp,hq,hp',hq',hpq⟩

example (d : ℕ) :
    Borsuk47.b d =
      sInf {n : ℕ | ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        Bornology.IsBounded S → 0 < Metric.diam S →
        ∃ c : EuclideanSpace ℝ (Fin d) → Fin n,
          ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S} := rfl

example (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin (Borsuk47.b d),
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.b_works d S hb hd

example (m : ℕ) :
    Borsuk47.N m = sInf {n : ℕ | Nonempty (Borsuk47.SphereCover m (Fin n))} := rfl

example (m : ℕ) : Nonempty (Borsuk47.SphereCover m (Fin (Borsuk47.N m))) :=
  Borsuk47.N_works m

example : Borsuk47.b 8 ≤ 47 := Borsuk47.b8_le_47
example : Borsuk47.b 8 ≤ 47 := Borsuk47.b8_via_N

example (d : ℕ) (h₁ : 4 ≤ d) (h₂ : d ≤ 8) :
    Borsuk47.b d ≤ Borsuk47.N (d - 2) + 3 :=
  Borsuk47.b_le_N_add_three h₁ h₂

example (d : ℕ) (h₁ : 4 ≤ d) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) (hc : Borsuk47.HasContactPair S) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin (Borsuk47.N (d - 2) + 2),
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.contact_N_add_two h₁ hb hd hc

section
variable {m : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Set (EuclideanSpace ℝ (Fin m)))
    (hclosed : ∀ i, IsClosed (A i))
    (hunit : ∀ i, ∀ x ∈ A i, ‖x‖ = 1)
    (hcover : ∀ x, ‖x‖ = 1 → ∃ i, x ∈ A i)
    (hinner : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, 0 ≤ ⟪x,y⟫)
include A hclosed hunit hcover hinner

example (h₁ : 2 ≤ m) (h₂ : m+2 ≤ 8)
    (S : Set (EuclideanSpace ℝ (Fin (m+2))))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ c : EuclideanSpace ℝ (Fin (m+2)) → Fin (Fintype.card ι + 3),
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.SphereCover.parts ⟨A,hclosed,hunit,hcover,hinner⟩ (by omega) h₂ hb hd

example (h₁ : 2 ≤ m) (S : Set (EuclideanSpace ℝ (Fin (m+2))))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S)
    (hc : Borsuk47.HasContactPair S) :
    ∃ c : EuclideanSpace ℝ (Fin (m+2)) → Fin (Fintype.card ι + 2),
      ∀ i, Metric.diam {x ∈ S | c x = i} < Metric.diam S :=
  Borsuk47.SphereCover.two_caps ⟨A,hclosed,hunit,hcover,hinner⟩ (by omega) hb hd hc
end

/- Numerical conclusion, independent of any literature comparison. -/
theorem Borsuk47.four_bounds :
    Borsuk47.b 5 ≤ 11 ∧ Borsuk47.b 6 ≤ 19 ∧ Borsuk47.b 7 ≤ 35 ∧ Borsuk47.b 8 ≤ 47 :=
  ⟨Borsuk47.b5_le_11, Borsuk47.b6_le_19, Borsuk47.b7_le_35, Borsuk47.b8_le_47⟩

#print axioms Borsuk47.four_bounds
#print axioms Borsuk47.borsuk8
#print axioms Borsuk47.borsuk4
#print axioms Borsuk47.borsuk5
#print axioms Borsuk47.borsuk6
#print axioms Borsuk47.borsuk7
#print axioms Borsuk47.Frame.shorter
#print axioms Borsuk47.Tight.cover
#print axioms Borsuk47.fromFan
#print axioms Borsuk47.fromDiameterPair
#print axioms Borsuk47.Six.count
#print axioms Borsuk47.Six.fan
#print axioms Borsuk47.avoid_all
#print axioms Borsuk47.contact46
#print axioms Borsuk47.contact_orthants
#print axioms Borsuk47.uniform47
#print axioms Borsuk47.uniform4
#print axioms Borsuk47.uniform5
#print axioms Borsuk47.uniform6
#print axioms Borsuk47.uniform7
#print axioms Borsuk47.SphereCover.partition
#print axioms Borsuk47.SphereCover.contacts
#print axioms Borsuk47.SphereCover.uniform
#print axioms Borsuk47.Tight.any_cover
#print axioms Borsuk47.Fan.avoid_subspace
#print axioms Borsuk47.b_works
#print axioms Borsuk47.N_works
#print axioms Borsuk47.b8_le_47
#print axioms Borsuk47.b8_via_N
#print axioms Borsuk47.b4_le_7
#print axioms Borsuk47.b5_le_11
#print axioms Borsuk47.b6_le_19
#print axioms Borsuk47.b7_le_35
#print axioms Borsuk47.b_le_N_add_three
#print axioms Borsuk47.contact_N_add_two
#print axioms Borsuk47.N6_le_44
#print axioms Borsuk47.SphereCover.min_labels
#print axioms Borsuk47.SphereCover.parts
#print axioms Borsuk47.SphereCover.two_caps
#print axioms Borsuk47.quartic_pos
#print axioms Borsuk47.side_margin
#print axioms Borsuk47.no_large_t
#print axioms Borsuk47.gap_clip
#print axioms Borsuk47.Frame.exact_cross
#print axioms Borsuk47.Tight.axial_formula
#print axioms Borsuk47.threshold_comparison
#print axioms Borsuk47.side_strict
#print axioms Borsuk47.RayCheck.totals
#print axioms Borsuk47.RayCheck.tests
#print axioms Borsuk47.RayCheck.actual
#print axioms Borsuk47.RayCheck.all_labels
#print axioms Borsuk47.GridCheck.grid
#print axioms Borsuk47.GridCheck.squared_slack
#print axioms Borsuk47.GridCheck.minimum
