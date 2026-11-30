import PEqualNP.Research.L_meta_8101.L_meta_8101_OfflineCheckpoint


namespace Cached8101.SixCore

theorem tenForcesTwo {c : Bool} {X Y : Finset V} (cx : X ⊆ sameColor c)
    (sx : X.card ≤ 3) (sy : Y.card ≤ 3) (ne : X ≠ Y)
    (ten : 10 ≤ (X.biUnion near ∩ Y.biUnion near).card) :
    (X ∩ Y).card = 2 ∧ (X ∩ Y).biUnion near ⊆ X.biUnion near ∩ Y.biUnion near ∧
    (X.biUnion near ∩ Y.biUnion near).card = 10 := by
  classical
  let C := X ∩ Y
  let L := X \ C
  let R := Y \ C
  let Cross := L.biUnion (fun l => R.biUnion (fun r => near l ∩ near r))
  have subC : C ⊆ X := Finset.inter_subset_left
  have subD : C ⊆ Y := Finset.inter_subset_right
  have cL : L.card + C.card = X.card := Finset.card_sdiff_add_card_eq_card subC
  have cR : R.card + C.card = Y.card := Finset.card_sdiff_add_card_eq_card subD
  have small : C.card ≤ 2 := by
    by_contra! h
    exact ne ((Finset.eq_of_subset_of_card_le subC (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le subD (by omega)))
  have cc := unionSize C (subC.trans cx)
  have cross : Cross.card ≤ L.card * R.card := by
    apply Finset.card_biUnion_le_card_mul
    intro l hl
    have h := Finset.card_biUnion_le_card_mul R (fun r => near l ∩ near r) 1 (fun r hr =>
      commonSmall l r (fun eq => (Finset.mem_sdiff.mp hl).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hl).1,eq ▸ (Finset.mem_sdiff.mp hr).1⟩)))
    simpa using h
  have incl : X.biUnion near ∩ Y.biUnion near ⊆ C.biUnion near ∪ Cross := by
    intro w hw
    obtain ⟨l,hl,wl⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hw).1
    obtain ⟨r,hr,wr⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hw).2
    by_cases lc : l ∈ C
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,lc,wl⟩)
    by_cases rc : r ∈ C
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,rc,wr⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_sdiff.mpr ⟨hl,lc⟩,
      Finset.mem_biUnion.mpr ⟨r,Finset.mem_sdiff.mpr ⟨hr,rc⟩,Finset.mem_inter.mpr ⟨wl,wr⟩⟩⟩)
  have cap := (Finset.card_le_card incl).trans (Finset.card_union_le (C.biUnion near) Cross)
  have mx := Nat.mul_le_mul (show L.card ≤ 3 - C.card by omega) (show R.card ≤ 3 - C.card by omega)
  have zero : C.card = 0 → (C.biUnion near).card = 0 := by
    intro hz
    rw [Finset.card_eq_zero.mp hz]
    simp
  have two : C.card = 2 := by
    by_contra neq
    have cases01 : C.card = 0 ∨ C.card = 1 := by omega
    rcases cases01 with h|h
    · have z := zero h
      rw [h] at mx
      omega
    · rw [h] at mx cc
      omega
  refine ⟨two,?_,le_antisymm (tripleIntersection cx sx sy ne) ten⟩
  intro v hv
  obtain ⟨l,hl,hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨l,(Finset.mem_inter.mp hl).1,hv⟩,
    Finset.mem_biUnion.mpr ⟨l,(Finset.mem_inter.mp hl).2,hv⟩⟩

theorem twoForcedLines {c : Bool} {D X Y : Finset V} {p q : V} (size : D.card = 12)
    (cx : X ⊆ sameColor c) (sx : X.card ≤ 3) (sy : Y.card ≤ 3) (ne : X ≠ Y)
    (hx : D.erase p ⊆ X.biUnion near) (hy : D.erase q ⊆ Y.biUnion near) :
    (X ∩ Y).card = 2 ∧ (X ∩ Y).biUnion near ⊆ D := by
  let E := (D.erase p).erase q
  have sub : E ⊆ X.biUnion near ∩ Y.biUnion near := by
    intro w hw
    obtain ⟨eq,hw⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_inter.mpr ⟨hx hw,hy (Finset.mem_erase.mpr ⟨eq,(Finset.mem_erase.mp hw).2⟩)⟩
  have low : 10 ≤ E.card := by
    simp only [E,Finset.card_erase_eq_ite,size]
    split <;> split <;> decide
  obtain ⟨two,lines,sz⟩ := tenForcesTwo cx sx sy ne (low.trans (Finset.card_le_card sub))
  have eq : E = X.biUnion near ∩ Y.biUnion near := Finset.eq_of_subset_of_card_le sub (sz ▸ low)
  refine ⟨two,?_⟩
  intro w hw
  have e : w ∈ E := eq ▸ lines hw
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp e).2).2

end Cached8101.SixCore


namespace Cached8101.SixCore

theorem twelveRigidity {c : Bool} {D F T : Finset V} (size : D.card = 12)
    (four : T.card = 4) (colorF : F ⊆ sameColor c) (two : F.card = 2)
    (full : F.biUnion near ⊆ D) (families : T → Finset V)
    (width : ∀ p, (families p).card ≤ 3) (cover : ∀ p : T, D.erase p.val ⊆ (families p).biUnion near) :
    ∃ X : Finset V, X.card ≤ 3 ∧ ∀ p, families p ⊆ X := by
  classical
  let R := D \ F.biUnion near
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
  have cnt := Finset.card_union_add_card_inter (near a) (near b)
  rw [nearFive,nearFive] at cnt
  have meet := commonSmall a b ab
  have both : near a ∪ near b ⊆ F.biUnion near := by
    intro w hw
    rcases Finset.mem_union.mp hw with h|h
    · exact Finset.mem_biUnion.mpr ⟨a,ha,h⟩
    · exact Finset.mem_biUnion.mpr ⟨b,hb,h⟩
  have le := Finset.card_le_card both
  have upper := unionSize F colorF
  have sumR := Finset.card_sdiff_add_card_eq_card full
  change R.card + _ = _ at sumR
  have three : R.card = 3 := by omega
  have outside {p : T} : F ⊆ families p := by
    intro l hl
    by_contra n
    have sub : (near l).erase p.val ⊆ near l ∩ (families p).biUnion near := by
      intro w hw
      obtain ⟨nw,hn⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_inter.mpr ⟨hn,cover p (Finset.mem_erase.mpr ⟨nw,full (Finset.mem_biUnion.mpr ⟨l,hl,hn⟩)⟩)⟩
    have h := (Finset.card_le_card sub).trans (onlyThreeMeet n (width p))
    rw [Finset.card_erase_eq_ite,nearFive] at h
    split at h <;> omega
  have third (p : T) : ∃ l : V, R.erase p.val ⊆ near l ∧ families p ⊆ insert l F := by
    let W := families p \ F
    have wc := Finset.card_sdiff_add_card_eq_card (outside (p := p))
    change W.card + _ = _ at wc
    have atMost : W.card ≤ 1 := by have := width p; omega
    have find {w} (hr : w ∈ R.erase p.val) : ∃ l ∈ W, w ∈ near l := by
      obtain ⟨np,hw⟩ := Finset.mem_erase.mp hr
      obtain ⟨hd,nf⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨l,hl,hn⟩ := Finset.mem_biUnion.mp (cover p (Finset.mem_erase.mpr ⟨np,hd⟩))
      exact ⟨l,Finset.mem_sdiff.mpr ⟨hl,fun h => nf (Finset.mem_biUnion.mpr ⟨l,h,hn⟩)⟩,hn⟩
    have nz : 0 < (R.erase p.val).card := by rw [Finset.card_erase_eq_ite,three]; split <;> decide
    obtain ⟨w,hw⟩ := Finset.card_pos.mp nz
    obtain ⟨l,hl,_⟩ := find hw
    refine ⟨l,?_,?_⟩
    · intro u hu
      obtain ⟨m,hm,hu'⟩ := find hu
      exact Finset.card_le_one.mp atMost m hm l hl ▸ hu'
    · intro m hm
      by_cases h : m ∈ F
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (Or.inl (Finset.card_le_one.mp atMost m (Finset.mem_sdiff.mpr ⟨hm,h⟩) l hl))
  obtain ⟨r,rt,nr⟩ := Finset.exists_mem_notMem_of_card_lt_card (show R.card < T.card by omega)
  obtain ⟨l,hl,_⟩ := third ⟨r,rt⟩
  rw [Finset.erase_eq_of_notMem nr] at hl
  refine ⟨insert l F,(Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro p
  obtain ⟨m,hm,sub⟩ := third p
  have eq : m = l := by
    by_contra ne
    have shared : R.erase p.val ⊆ near m ∩ near l := fun w hw =>
      Finset.mem_inter.mpr ⟨hm hw,hl (Finset.mem_erase.mp hw).2⟩
    have h := (Finset.card_le_card shared).trans (commonSmall m l ne)
    rw [Finset.card_erase_eq_ite,three] at h
    split at h <;> omega
  exact eq ▸ sub

end Cached8101.SixCore

namespace Cached8101.SixCore

theorem atMostEleven {A B : Fin 20 → Finset V} (hd : ∀ i, Disjoint (A i) (B i))
    (h4 : Bound4 A B) (hr : RepresentsCovers A B) {f : V → OperandId 20}
    (ho : ∀ v, Owns A B v (f v)) (pref : PrefersSingles A B f)
    (four : (paired f).card = 4) (c : Bool) : (core A B c).card ≤ 11 := by
  classical
  by_contra! large
  let D := core A B c
  let T := tagged f c
  have cap := atMostTwelve hd h4 hr ho pref four c
  have size : D.card = 12 := by change (core A B c).card = 12; omega
  have fourT : T.card = 4 := (taggedCount ho c).trans four
  let data (p : T) := coverByThree hd h4 hr ho pref four c p.property
  let families (p : T) := (data p).choose
  have cx (p : T) : families p ⊆ sameColor (!c) := (data p).choose_spec.1
  have width (p : T) : (families p).card ≤ 3 := (data p).choose_spec.2.1
  have cover (p : T) : D.erase p.val ⊆ (families p).biUnion near := (data p).choose_spec.2.2.1
  have noCommon (X : Finset V) (sx : X.card ≤ 3) (sub : ∀ p, families p ⊆ X) : False := by
    have mate (p : T) : ∃ l ∈ X, f l = f p.val := by
      obtain ⟨l,hl,_,e⟩ := (data p).choose_spec.2.2.2
      exact ⟨l,sub p hl,e⟩
    let g (p : T) : X := ⟨(mate p).choose,(mate p).choose_spec.1⟩
    have sp (p : T) : f (g p).val = f p.val := (mate p).choose_spec.2
    have inj : Function.Injective g := by
      intro p q eq
      have cp := mem_sameColor.mp (Finset.mem_filter.mp p.property).1
      have cq := mem_sameColor.mp (Finset.mem_filter.mp q.property).1
      exact Subtype.ext (sameOwnerInjective ho (cp.trans cq.symm)
        ((sp p).symm.trans ((congrArg (fun m : X => f m.val) eq).trans (sp q))))
    have le : T.card ≤ X.card := by simpa using Fintype.card_le_of_injective g inj
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let r : T := ⟨z,hz⟩
  have diff : ∃ p : T, families p ≠ families r := by
    by_contra! same
    exact noCommon (families r) (width r) (fun p => (same p).subset)
  obtain ⟨p,hp⟩ := diff
  obtain ⟨two,full⟩ := twoForcedLines size (cx p) (width p) (width r) hp (cover p) (cover r)
  obtain ⟨X,sx,sub⟩ := twelveRigidity size fourT
    (Finset.inter_subset_left.trans (cx p)) two full families width cover
  exact noCommon X sx sub

end Cached8101.SixCore

namespace Cached8101

theorem refinedFourShared (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    (∀ c, 6 ≤ (SixCore.core K.A K.B c).card ∧ (SixCore.core K.A K.B c).card ≤ 11) ∧
    ∃ c, 7 ≤ (SixCore.core K.A K.B c).card := by
  obtain ⟨low,big⟩ := SixCore.oneColorNeedsSeven K.disjoint K.width K.covers ho pref four
  exact ⟨fun c => ⟨low c,SixCore.atMostEleven K.disjoint K.width K.covers ho pref four c⟩,big⟩

end Cached8101

#print axioms Cached8101.refinedFourShared
