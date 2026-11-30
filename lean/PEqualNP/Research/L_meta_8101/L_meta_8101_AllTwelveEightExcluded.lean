import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveEightLastFrame
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired vertices near
theorem sevenFullPencilFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (b : (core K.A K.B (!c)).card=8) (k : (paired f).card=7)
    (fr : SmallFrame K f c) (tr : TwelveRouting K f c) (one : secondary K f c fr.j={tr.idle})
    {y} (yc : color y=c) (full : near y⊆core K.A K.B (!c)) (dis : Disjoint (near y) (vertices K.A K.B tr.idle)) : False := by
  classical
  let D := core K.A K.B (!c)
  let T := tagged f (!c)
  let Y := near y
  let B := sector K (!c) (f y)
  have bs : B.card≤1 := by
    by_cases inside : y∈core K.A K.B c
    · exact tr.thin _ inside
    · have single : ∃ i, vertices K.A K.B i = {y} := by by_contra no; exact inside (coreMem.mpr ⟨yc,no⟩)
      have sub : B⊆vertices K.A K.B (f y) := Finset.inter_subset_left
      have le := Finset.card_le_card sub
      rw [pref y single,Finset.card_singleton] at le
      exact le
  have tc : T.card=7 := (taggedCount ho (!c)).trans k
  have dc : D.card=8 := b
  have es := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  change (D \ T).card + T.card = D.card at es
  have diff : Y \ T ⊆ D \ T := fun q qm => Finset.mem_sdiff.mpr ⟨full (Finset.mem_sdiff.mp qm).1,(Finset.mem_sdiff.mp qm).2⟩
  have left := Finset.card_le_card diff
  have d1 := Finset.card_sdiff_add_card_inter Y T
  have d2 := Finset.card_sdiff_add_card_inter (Y ∩ T) B
  have cap : (Y ∩ T ∩ B).card≤B.card := Finset.card_le_card Finset.inter_subset_right
  have ys : Y.card=5 := nearFive _
  let J := (Y ∩ T) \ B
  have enough : 2≤J.card := by change 2≤((Y ∩ T) \ B).card; omega
  obtain ⟨v,vm,w,wm,vw⟩ := Finset.one_lt_card.mp enough
  have hit (p) (pm : p∈J) := (Finset.mem_inter.mp (Finset.mem_sdiff.mp pm).1).2
  have distinct : f v≠f w := fun e => vw (sameOwnerInjective ho
    ((mem_sameColor.mp (Finset.mem_filter.mp (hit v vm)).1).trans (mem_sameColor.mp (Finset.mem_filter.mp (hit w wm)).1).symm) e)
  have choose : ∃ p∈J, f p≠f y := by
    by_cases same : f v=f y
    · exact ⟨w,wm,fun e => distinct (same.trans e.symm)⟩
    · exact ⟨v,vm,same⟩
  obtain ⟨p,pm,ne⟩ := choose
  obtain ⟨yi,wb⟩ := Finset.mem_sdiff.mp pm
  obtain ⟨py,pt⟩ := Finset.mem_inter.mp yi
  have pd := taggedInCore ho pref (!c) pt
  have pc := (coreMem.mp pd).1
  obtain ⟨m,mc,me,_⟩ := tagPartner ho pt
  obtain ⟨X,out,wx,cov⟩ := chosenPencils K (P := fun t => t≠y) fr.big pd (by
    intro s sr
    obtain ⟨sj,sp⟩ := Finset.mem_erase.mp sr
    have ps := mem_positions.mp sp
    by_cases own : s=f p
    · exact ⟨m,Finset.mem_inter.mpr ⟨own.symm ▸ me ▸ (ho m).1,mem_sameColor.mpr mc⟩,
        fun e => ne (me.symm.trans (congrArg f e))⟩
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ps own) with free|used
    · have sec : s∈secondary K f c fr.j := Finset.mem_erase.mpr ⟨sj,free⟩
      have eq := Finset.mem_singleton.mp (one ▸ sec)
      exact (Finset.disjoint_left.mp dis py (eq ▸ ps)).elim
    · obtain ⟨z,zm,zs⟩ := Finset.mem_image.mp used
      have zc := (coreMem.mp (Finset.mem_sdiff.mp zm).1).1
      exact ⟨z,Finset.mem_inter.mpr ⟨zs ▸ (ho z).1,mem_sameColor.mpr zc⟩,
        fun eq => wb (Finset.mem_inter.mpr ⟨(eq ▸ zs).symm ▸ ps,mem_sameColor.mpr pc⟩)⟩)
  have sub : Y.erase p ⊆ near y ∩ X.biUnion near := by
    intro q qm; obtain ⟨qp,qy⟩ := Finset.mem_erase.mp qm
    exact Finset.mem_inter.mpr ⟨qy,cov (Finset.mem_erase.mpr ⟨qp,full qy⟩)⟩
  have s := (Finset.card_le_card sub).trans (pencilMeets (fun hy => out y hy rfl))
  have er := Finset.card_erase_add_one py
  change (Y.erase p).card+1=Y.card at er
  omega

theorem noTwelveEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : 6≤(paired f).card)
    {c} (a : (core K.A K.B c).card=12) (b : (core K.A K.B (!c)).card=8) : False := by
  by_cases k : (paired f).card=6
  · exact sixTwelveEight K ho pref k a b
  have t := Finset.card_le_card (taggedInCore ho pref (!c))
  rw [taggedCount ho,b] at t
  obtain ⟨fr⟩ := smallFrame K ho pref a b
  obtain ⟨tr⟩ := twelveRouting K ho pref a b
  obtain ⟨k7,one,y,yc,full,dis⟩ := saturatedFrame K ho pref a b (by omega) t fr tr
  exact sevenFullPencilFalse K ho pref b k7 fr tr one yc full dis
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noTwelveEight
