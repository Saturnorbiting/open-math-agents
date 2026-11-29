import FormalConjectures.ErdosProblems.«1171»

-- Problem: Erdős Problem 1171 — mono k
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1171.lean:62 (declaration Erdos1171.erdos_1171.variants.mono_k)
-- Credit: @Saturnorbiting (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof idea. The upstream statement leaves the universe of its hypothesis and the universe of
-- its conclusion independent, so the proof has two parts.
-- transfer: ω_1^2 and ω_1 * ω have the same order type in every universe, so an order
--   isomorphism between the index types carries colorings and homogeneous sets across
--   universes; order types and cardinalities agree up to lift.
-- mono: a coloring with j + 1 colors is a coloring with k + 1 colors through Fin.castLE.
--   A color-0 set stays a color-0 set. A set of cardinality 3 has two distinct points, so its
--   common color comes from a nonzero color c of the small coloring, and the set has color c.

open Cardinal Ordinal

universe u v

namespace MonoKHelpers

theorem mono {α β : Ordinal.{u}} {j k : ℕ} (hjk : j ≤ k)
    (hk : OrdinalMultiColorRamsey α β 3 k) : OrdinalMultiColorRamsey α β 3 j := by
  intro col
  have hle : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
  have hz : Fin.castLE hle (0 : Fin (j + 1)) = 0 := Fin.ext (by simp)
  rcases hk (fun e => Fin.castLE hle (col e)) with ⟨A, hA, hP⟩ | ⟨i, A, hA, hcard⟩
  · refine Or.inl ⟨A, fun x hx y hy hxy => ?_, hP⟩
    have h : Fin.castLE hle (col s(x, y)) = 0 := hA x hx y hy hxy
    exact Fin.castLE_injective hle (h.trans hz.symm)
  · have h2 : (2 : Cardinal) ≤ Cardinal.mk A := by rw [hcard]; norm_num
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := Cardinal.two_le_iff.mp h2
    have hxy : x ≠ y := fun h => hne (Subtype.ext h)
    have hc : Fin.castLE hle (col s(x, y)) = i.succ := hA x hx y hy hxy
    have hc0 : col s(x, y) ≠ 0 := by
      intro h0
      rw [h0, hz] at hc
      exact Fin.succ_ne_zero i hc.symm
    refine Or.inr ⟨(col s(x, y)).pred hc0, A, fun x' hx' y' hy' hxy' => ?_, hcard⟩
    rw [Fin.succ_pred]
    have h' : Fin.castLE hle (col s(x', y')) = i.succ := hA x' hx' y' hy' hxy'
    exact Fin.castLE_injective hle (h'.trans hc.symm)

theorem transfer {α₁ β₁ : Ordinal.{u}} {α₂ β₂ : Ordinal.{v}} {k : ℕ}
    (hα : Ordinal.lift.{v} α₁ = Ordinal.lift.{u} α₂)
    (hβ : Ordinal.lift.{v} β₁ = Ordinal.lift.{u} β₂)
    (hk : OrdinalMultiColorRamsey α₁ β₁ 3 k) : OrdinalMultiColorRamsey α₂ β₂ 3 k := by
  have hiso : Nonempty (((· < ·) : α₂.ToType → α₂.ToType → Prop) ≃r
      ((· < ·) : α₁.ToType → α₁.ToType → Prop)) := by
    apply Ordinal.lift_type_eq.{v, u, 0}.mp
    rw [Ordinal.type_toType, Ordinal.type_toType]
    exact hα.symm
  obtain ⟨f⟩ := hiso
  let e : α₂.ToType ≃o α₁.ToType := OrderIso.ofRelIsoLT f
  intro col
  rcases hk (fun s => col (Sym2.map e.symm s)) with ⟨A, hA, hT⟩ | ⟨i, A, hA, hC⟩
  · refine Or.inl ⟨e ⁻¹' A, fun x hx y hy hxy => ?_, ?_⟩
    · have h := hA (e x) hx (e y) hy (e.injective.ne hxy)
      simpa using h
    · let r : ((· < ·) : (e ⁻¹' A) → (e ⁻¹' A) → Prop) ≃r ((· < ·) : A → A → Prop) :=
        { toEquiv := e.toEquiv.subtypeEquiv (fun x => Iff.rfl)
          map_rel_iff' := fun {a b} => by
            show e a.1 < e b.1 ↔ a.1 < b.1
            exact e.lt_iff_lt }
      have h2 : Ordinal.lift.{u} (typeLT (e ⁻¹' A)) = Ordinal.lift.{u} β₂ := by
        rw [← hβ, ← hT]
        exact r.ordinal_lift_type_eq
      exact Ordinal.lift_inj.mp h2
  · refine Or.inr ⟨i, e ⁻¹' A, fun x hx y hy hxy => ?_, ?_⟩
    · have h := hA (e x) hx (e y) hy (e.injective.ne hxy)
      simpa using h
    · have h1 : Cardinal.lift.{u} (Cardinal.mk (e ⁻¹' A)) = Cardinal.lift.{v} (Cardinal.mk A) :=
        Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv.subtypeEquiv (fun x => Iff.rfl)⟩
      have h2 : Cardinal.lift.{u} (Cardinal.mk (e ⁻¹' A)) = Cardinal.lift.{u} (3 : Cardinal.{v}) := by
        rw [h1, hC]
        simp
      exact Cardinal.lift_inj.mp h2

end MonoKHelpers

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k hjk hk
  apply MonoKHelpers.mono hjk
  apply MonoKHelpers.transfer _ _ hk
  · simp only [pow_two, Ordinal.lift_mul, Ordinal.lift_omega, Ordinal.lift_one]
  · simp only [Ordinal.lift_mul, Ordinal.lift_omega, Ordinal.lift_one, Ordinal.lift_omega0]
