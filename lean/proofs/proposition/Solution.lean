import Target

open scoped BigOperators DirectSum

-- A finite collection of nonzero elements of a finitely generated abelian group
-- remains nonzero in a finite abelian image.
private theorem finite_separation (G : Type) [AddCommGroup G] [AddGroup.FG G]
    (V : Finset G) (hV : ∀ g ∈ V, g ≠ 0) :
    ∃ (H : Type) (_hH : AddCommGroup H) (_ : Finite H),
      ∃ f : G →+ H, ∀ g ∈ V, f g ≠ 0 := by
  classical
  obtain ⟨n, ι, fi, p, hp, a, ⟨e⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod G
  let : Fintype ι := fi
  let M := V.sup (fun g => Finset.univ.sup (fun i : Fin n => ((e g).1 i).natAbs)) + 1
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  let (i : ι) : NeZero (p i ^ a i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let K := ⨁ i : ι, ZMod (p i ^ a i)
  have : Finite K := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let H := (Fin n → ZMod M) × K
  let f : G →+ H :=
    { toFun := fun g => (fun i => (((e g).1 i : ℤ) : ZMod M), (e g).2)
      map_zero' := by
        apply Prod.ext
        · funext i
          simp
        · simp
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          change (((e (x+y)).1 i : ℤ) : ZMod M) =
            (((e x).1 i : ℤ) : ZMod M) + (((e y).1 i : ℤ) : ZMod M)
          simp
        · change (e (x+y)).2 = (e x).2 + (e y).2
          simp }
  refine ⟨H, inferInstance, inferInstance, f, ?_⟩
  intro g hg hfg
  apply hV g hg
  apply e.injective
  rw [map_zero]
  apply Prod.ext
  · ext i
    have hz : (((e g).1 i : ℤ) : ZMod M) = 0 :=
      congrArg (fun x : H => x.1 i) hfg
    have hd : (M : ℤ) ∣ (e g).1 i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hdn : M ∣ ((e g).1 i).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hle : ((e g).1 i).natAbs ≤ V.sup
        (fun g => Finset.univ.sup (fun i : Fin n => ((e g).1 i).natAbs)) :=
      (Finset.le_sup (f := fun i : Fin n => ((e g).1 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun g => Finset.univ.sup
          (fun i : Fin n => ((e g).1 i).natAbs)) hg)
    have hzero : ((e g).1 i).natAbs = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdn
      dsimp [M] at this
      omega
    simpa using hzero
  · exact congrArg (fun x : H => x.2) hfg

private theorem count_table {G : Type} [AddCommGroup G] {r : ℕ} {S : Set G}
    (e : Fin r ≃ S) (T : Finset (Fin r × Fin r × Fin r))
    (ht : ∀ t : Fin r × Fin r × Fin r, t ∈ T ↔
      (e t.1 : G) + (e t.2.1 : G) = (e t.2.2 : G)) :
    sheffieldXiCayleyTripleCount S = T.card := by
  classical
  let E := e.prodCongr (e.prodCongr e)
  let E' : ↥T ≃ {t : S × S × S // (t.1 : G) + (t.2.1 : G) = (t.2.2 : G)} :=
    Equiv.subtypeEquiv E ht
  rw [sheffieldXiCayleyTripleCount, ← Nat.card_congr E', Nat.card_eq_fintype_card,
    Fintype.card_coe]

private theorem basis_eq {r : ℕ} (i : Fin r) :
    sheffieldXiCayleyBasisVector i = Pi.basisFun ℤ (Fin r) i := by
  classical
  ext j
  simp [sheffieldXiCayleyBasisVector, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private theorem to_table (r c : ℕ) :
    sheffieldXiCayleyRealizable r c → sheffieldXiCayleyRelationCriterion r c := by
  classical
  rintro ⟨G, hfin, hG, S, h0, hneg, hcard, hcount⟩
  let := hfin
  let := hG
  let := Fintype.ofFinite S
  let enum : Fin r ≃ S := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact hcard)).symm
  let s (i : Fin r) : G := (enum i : G)
  let inv (i : Fin r) := enum.symm ⟨-s i, hneg (s i) (enum i).property⟩
  let T : Finset (Fin r × Fin r × Fin r) :=
    Finset.univ.filter fun t => s t.1 + s t.2.1 = s t.2.2
  have hinv (i) : s (inv i) = -s i := by simp [s, inv]
  have hs : Function.Injective s := fun i j h => enum.injective (Subtype.ext h)
  have ht (t) : t ∈ T ↔ s t.1 + s t.2.1 = s t.2.2 := by simp [T]
  let f : (Fin r → ℤ) →ₗ[ℤ] G := (Pi.basisFun ℤ (Fin r)).constr ℤ s
  have hf (i) : f (sheffieldXiCayleyBasisVector i) = s i := by
    rw [basis_eq]
    exact (Pi.basisFun ℤ (Fin r)).constr_basis ℤ s i
  let L := sheffieldXiCayleyRelationLattice inv T
  have hL : L ≤ f.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with ⟨i, rfl⟩ | ⟨t, htT, rfl⟩
    · change _ ∈ f.ker
      rw [LinearMap.mem_ker, map_add, hf, hf, hinv, add_neg_cancel]
    · change _ ∈ f.ker
      rw [LinearMap.mem_ker, map_sub, map_add, hf, hf, hf, (ht t).mp htT, sub_self]
  refine ⟨inv, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hs
    rw [hinv, hinv, neg_neg]
  · rw [← hcount, count_table enum T ht]
  · intro i hi
    have he : s i = 0 := by simpa only [LinearMap.mem_ker, hf] using hL hi
    exact h0 (he ▸ (enum i).property)
  · intro i j hij hm
    have he : s i - s j = 0 := by simpa only [LinearMap.mem_ker, map_sub, hf] using hL hm
    exact hij (hs (sub_eq_zero.mp he))
  · intro t htT hm
    have he : s t.1 + s t.2.1 - s t.2.2 = 0 := by
      simpa only [LinearMap.mem_ker, map_sub, map_add, hf] using hL hm
    exact htT ((ht t).mpr (sub_eq_zero.mp he))

private theorem from_table (r c : ℕ) :
    sheffieldXiCayleyRelationCriterion r c → sheffieldXiCayleyRealizable r c := by
  classical
  rintro ⟨inv, T, hinv, hcard, hzero, hdiff, hmissing⟩
  let L := sheffieldXiCayleyRelationLattice inv T
  let Q := (Fin r → ℤ) ⧸ L
  let q : (Fin r → ℤ) →ₗ[ℤ] Q := L.mkQ
  let e := @sheffieldXiCayleyBasisVector r
  have : AddGroup.FG Q := Module.Finite.iff_addGroup_fg.mp inferInstance
  let V₀ : Finset Q := Finset.univ.image fun i : Fin r => q (e i)
  let V₁ : Finset Q := (Finset.univ.filter fun t : Fin r × Fin r => t.1 ≠ t.2).image
    fun t => q (e t.1 - e t.2)
  let V₂ : Finset Q := (Finset.univ.filter fun t : Fin r × Fin r × Fin r => t ∉ T).image
    fun t => q (e t.1 + e t.2.1 - e t.2.2)
  let V := V₀ ∪ V₁ ∪ V₂
  have hq (x : Fin r → ℤ) : q x = 0 ↔ x ∈ L := Submodule.Quotient.mk_eq_zero L
  have hV : ∀ g ∈ V, g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_union.mp hg with hg | hg
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hg
        exact fun h => hzero i ((hq _).mp h)
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
        exact fun h => hdiff t.1 t.2 (Finset.mem_filter.mp ht).2 ((hq _).mp h)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
      exact fun h => hmissing t (Finset.mem_filter.mp ht).2 ((hq _).mp h)
  obtain ⟨G, hG, hfinite, f, hf⟩ := finite_separation Q V hV
  let := hG
  let := hfinite
  let s (i : Fin r) := f (q (e i))
  have hs0 (i) : s i ≠ 0 := by
    apply hf
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hs : Function.Injective s := by
    intro i j hij
    by_contra hne
    have h := hf (q (e i - e j)) (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j), hne⟩))))
    apply h
    simpa only [map_sub, sub_eq_zero, s] using hij
  have hinvs (i) : s (inv i) = -s i := by
    have hm : e i + e (inv i) ∈ L :=
      Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    have h := congrArg f ((hq _).mpr hm)
    simp only [map_add, map_zero] at h
    change s i + s (inv i) = 0 at h
    exact eq_neg_of_add_eq_zero_right h
  have ht (t : Fin r × Fin r × Fin r) :
      t ∈ T ↔ s t.1 + s t.2.1 = s t.2.2 := by
    constructor
    · intro htT
      have hm : e t.1 + e t.2.1 - e t.2.2 ∈ L :=
        Submodule.subset_span (Or.inr ⟨t, htT, rfl⟩)
      have h := congrArg f ((hq _).mpr hm)
      simpa only [map_add, map_sub, map_zero, sub_eq_zero, s] using h
    · intro he
      by_contra htT
      apply hf (q (e t.1 + e t.2.1 - e t.2.2))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htT⟩)))
      simpa only [map_add, map_sub, sub_eq_zero, s] using he
  let S := Set.range s
  let enum : Fin r ≃ S := Equiv.ofInjective s hs
  refine ⟨G, hfinite, hG, S, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact hs0 i hi
  · rintro _ ⟨i, rfl⟩
    exact ⟨inv i, hinvs i⟩
  · rw [← Nat.card_congr enum, Nat.card_fin]
  · rw [count_table enum T ht, hcard]

theorem wishpool_solution : wishpool_target_prop := by
  intro r c
  exact ⟨to_table r c, from_table r c⟩
