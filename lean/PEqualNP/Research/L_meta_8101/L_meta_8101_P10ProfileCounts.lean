import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileRoute
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 800000
namespace ProfileRoute
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} (R : ProfileRoute K f c)
noncomputable abbrev n (s) := (R.toPacking.group s).card
noncomputable abbrev h (K : Candidate) (f : V→OperandId 20) (c s) := (tagHeld K f c s).card
noncomputable abbrev v (K : Candidate) (f : V→OperandId 20) (c s) := (fringeHeld K f c s).card
theorem groupInHeld (s) : R.toPacking.group s⊆tagHeld K f c s := by
  intro p pg; obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  exact Finset.mem_inter.mpr ⟨pt,ps ▸ R.holds p pt⟩

theorem perTag {p s} (pg : p∈R.toPacking.group s) :
    h K f c s-1≤degree (tagged f c) (R.toPacking.mate p) ∧ v K f c s≤degree (fringe K f c) (R.toPacking.mate p) := by
  classical
  obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  have loc (q) (qs : q∈vertices K.A K.B s) (qc : q∈sameColor c) (qp : q≠p) : q∈near (R.toPacking.mate p):=
    R.localize p pt q (Finset.mem_inter.mpr ⟨ps ▸ qs,qc⟩) qp
  constructor
  · have incl : (tagHeld K f c s).erase p⊆(tagged f c).filter (fun q => q∈near (R.toPacking.mate p)):=by
      intro q qm; obtain ⟨qp,qh⟩:=Finset.mem_erase.mp qm; obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qh
      exact Finset.mem_filter.mpr ⟨qt,loc q qs (Finset.mem_filter.mp qt).1 qp⟩
    have er:=Finset.card_erase_add_one (R.groupInHeld s pg)
    have cap:=Finset.card_le_card incl; change _≤degree (tagged f c) (R.toPacking.mate p) at cap; unfold h; omega
  · apply Finset.card_le_card; intro q qm; obtain ⟨qv,qs⟩:=Finset.mem_inter.mp qm
    obtain ⟨qd,qt⟩:=Finset.mem_sdiff.mp qv
    exact Finset.mem_filter.mpr ⟨qv,loc q qs (mem_sameColor.mpr (coreMem.mp qd).1) (fun eq => qt (eq ▸ pt))⟩

theorem account (w : OperandId 20→Nat) (Q : Finset V)
    (charge : ∀s,∀p∈R.toPacking.group s,w s≤degree Q (R.toPacking.mate p)) :
    (∑s∈labelsAll K f c,R.n s*w s)≤edges Q (tagged f (!c)) := by
  classical
  let T:=tagged f c; let J:=labelsAll K f c
  have each (s) (_ : s∈J) : R.n s*w s≤∑p∈R.toPacking.group s,degree Q (R.toPacking.mate p):=by
    simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum (charge s)
  have sum:=Finset.sum_le_sum each
  have map : (T : Set V).MapsTo R.toPacking.label ↑J:=fun p pt => R.toPacking.labels p pt
  unfold Packing.group at sum; rw [Finset.sum_fiberwise_of_maps_to map] at sum
  exact sum.trans (by rw [←Finset.sum_image R.toPacking.unique]; exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates))

theorem totalCharges :
    (∑s∈labelsAll K f c,R.n s*(h K f c s-1))≤edges (tagged f c) (tagged f (!c)) ∧
    (∑s∈labelsAll K f c,R.n s*v K f c s)≤edges (fringe K f c) (tagged f (!c)) :=
  ⟨R.account _ _ (fun _ _ pg => (R.perTag pg).1),R.account _ _ (fun _ _ pg => (R.perTag pg).2)⟩

theorem wholeHeld {s} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f) :
    h K f c s+v K f c s=(core K.A K.B c∩vertices K.A K.B s).card := by
  classical
  have sub:=taggedInCore ho pref c
  have eq : tagHeld K f c s∪fringeHeld K f c s=core K.A K.B c∩vertices K.A K.B s:=by
    ext p; simp only [tagHeld,fringeHeld,fringe,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    constructor
    · rintro (⟨pt,ps⟩|⟨⟨pc,_⟩,ps⟩); exact ⟨sub pt,ps⟩; exact ⟨pc,ps⟩
    · rintro ⟨pc,ps⟩; by_cases pt : p∈tagged f c <;> simp [pt,pc,ps]
  have dis : Disjoint (tagHeld K f c s) (fringeHeld K f c s):=Finset.disjoint_left.mpr
    (fun p a b => (Finset.mem_sdiff.mp (Finset.mem_inter.mp b).1).2 (Finset.mem_inter.mp a).1)
  exact (Finset.card_union_of_disjoint dis).symm.trans (congrArg Finset.card eq)

theorem holdBounds (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f) {d}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d) (s) :
    R.n s≤h K f c s ∧ R.n s≤3 ∧ (0<R.n s → h K f c s+v K f c s≤d+1) ∧
    (2≤R.n s → h K f c s+v K f c s≤3) := by
  have eq:=wholeHeld (c:=c) (s:=s) ho pref
  refine ⟨Finset.card_le_card (R.groupInHeld s),R.toPacking.groupCapThree s,?_,?_⟩
  · intro nz; obtain ⟨p,pg⟩:=Finset.card_pos.mp nz
    obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
    let H:=core K.A K.B c∩vertices K.A K.B s
    have ph : p∈H:=Finset.mem_inter.mpr ⟨taggedInCore ho pref c pt,ps ▸ R.holds p pt⟩
    have sub : H.erase p⊆(core K.A K.B c).filter (fun q => q∈near (R.toPacking.mate p)):=by
      intro q qm; obtain ⟨qp,qh⟩:=Finset.mem_erase.mp qm; obtain ⟨qd,qs⟩:=Finset.mem_inter.mp qh
      exact Finset.mem_filter.mpr ⟨qd,R.localize p pt q (Finset.mem_inter.mpr ⟨ps ▸ qs,mem_sameColor.mpr (coreMem.mp qd).1⟩) qp⟩
    have cnt:=Finset.card_le_card sub; change _≤degree (core K.A K.B c) (R.toPacking.mate p) at cnt
    have lim:=cap _ (taggedInCore ho pref (!c) (R.toPacking.mates p pt)); have er:=Finset.card_erase_add_one ph
    change _=H.card at eq; omega
  · intro two
    have inc : R.toPacking.group s⊆localizedTags K f c s:=by
      intro p pg; obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
      refine localizedMem.mpr ⟨pt,⟨Finset.mem_inter.mpr ⟨ps ▸ R.holds p pt,(Finset.mem_filter.mp pt).1⟩,R.toPacking.mate p,R.same p pt,?_⟩⟩
      intro q qm; obtain ⟨qp,qs⟩:=Finset.mem_erase.mp qm; exact R.localize p pt q (ps ▸ qs) qp
    have b:=twoTagsBoundSector K ho (two.trans (Finset.card_le_card inc))
    have sub : core K.A K.B c∩vertices K.A K.B s⊆sector K c s:=fun p hm =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).2,mem_sameColor.mpr (coreMem.mp (Finset.mem_inter.mp hm).1).1⟩
    exact eq.le.trans ((Finset.card_le_card sub).trans b)
end ProfileRoute
end Cached8101.Cross
#print axioms Cached8101.Cross.ProfileRoute.holdBounds
