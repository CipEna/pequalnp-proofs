import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Visitors
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9GlobalFloor
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 1000000
theorem visitorOrSpare (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    let k:=(paired f).card; let d:=(incidentOwners f c).card
    let z:=edges (tagged f c) (tagged f (!c))
    let j:=(liveLabels K f c ∪ unpairedCoreSigns K f c).card; let p:=(pureSigns K f c).card
    (2*k+d≤z+j+p ∧ 4*k+d≤z+4*j+2*p) ∨ (2*k+d+2≤z+2*j ∧ 4*k+d+6≤z+6*j) := by
  classical
  let T:=tagged f c
  let M:=tagged f (!c)
  let J:=liveLabels K f c ∪ unpairedCoreSigns K f c
  let H (s : OperandId 20):=T∩vertices K.A K.B s
  have ex (p : V) : ∃s m,p∈T → s∈J ∧ p∈vertices K.A K.B s ∧ m∈M ∧ f m=f p ∧
      ∀q∈T,q∈vertices K.A K.B s → q≠p → q∈near m := by
    by_cases pt : p∈T
    · obtain ⟨s,sm,ps,m,mt,eq,loc⟩:=exposedWitness K ho pref (Finset.Subset.refl T) (Finset.empty_subset (sameColor (!c)))
        (fun _ _ y ym => (Finset.notMem_empty y ym).elim) pt
      have sub:= (Finset.mem_filter.mp sm).1
      have sj : s∈J:=by
        rcases Finset.mem_union.mp sub with fr|ow
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun dis => Finset.disjoint_left.mp dis ps (taggedInCore ho pref c pt)⟩)
        · exact Finset.mem_union_right _ ow
      exact ⟨s,m,fun _ => ⟨sj,ps,mt,eq,loc⟩⟩
    · exact ⟨(0,false),p,fun h => (pt h).elim⟩
  choose lab mate h using ex
  let U:=T.image lab
  have uj : U⊆J:=Finset.image_subset_iff.mpr (fun p pt => (h p pt).1)
  have mi : Set.InjOn mate ↑T:=by
    intro p pt q qt eq
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have qc:=mem_sameColor.mp (Finset.mem_filter.mp qt).1
    exact sameOwnerInjective ho (pc.trans qc.symm)
      ((h p pt).2.2.2.1.symm.trans ((congrArg f eq).trans (h q qt).2.2.2.1))
  let D : Packing T M U:=⟨lab,mate,fun _ pt => Finset.mem_image_of_mem lab pt,
    fun p pt => (h p pt).2.2.1,mi,fun p pt q qt eq ne => (h p pt).2.2.2.2 q qt (eq ▸ (h q qt).2.1) ne⟩
  have k : T.card=(paired f).card:=taggedCount ho c
  have dm (p) (pt : p∈T) : f (D.mate p)=f p:=(h p pt).2.2.2.1
  have diag : D.diagonal=incidentOwners f c := by
    ext p
    simp only [Packing.diagonal,incidentOwners,Finset.mem_filter]
    constructor
    · rintro ⟨pt,hit⟩
      exact ⟨pt,D.mate p,D.mates p pt,(dm p pt).symm,hit⟩
    · rintro ⟨pt,m,mt,mp,hit⟩
      have mc:=mem_sameColor.mp (Finset.mem_filter.mp mt).1
      have qc:=mem_sameColor.mp (Finset.mem_filter.mp (D.mates p pt)).1
      exact ⟨pt,(sameOwnerInjective ho (mc.trans qc.symm) (mp.symm.trans (dm p pt).symm)) ▸ hit⟩
  dsimp only
  by_cases eq : U=J
  · left
    let P:=U∩pureSigns K f c
    have pu : P⊆U:=Finset.inter_subset_left
    have cv : T⊆P.biUnion H:=by
      intro p pt
      obtain ⟨s,ps,fr,mem⟩:=corePureSign K ho (taggedInCore ho pref c pt)
      have pv:=(Finset.mem_inter.mp mem).1
      have su : s∈U:=eq ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun dis => Finset.disjoint_left.mp dis pv (taggedInCore ho pref c pt)⟩)
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_inter.mpr ⟨su,ps⟩,Finset.mem_inter.mpr ⟨pt,pv⟩⟩
    have sub (s) : D.group s⊆H s := by
      intro x xg; obtain ⟨xt,xl⟩:=Finset.mem_filter.mp xg
      exact Finset.mem_inter.mpr ⟨xt,xl ▸ (h x xt).2.1⟩
    have nz (s) (sm : s∈U) : (D.group s).Nonempty:=by
      obtain ⟨x,xt,xs⟩:=Finset.mem_image.mp sm
      exact ⟨x,Finset.mem_filter.mpr ⟨xt,xs⟩⟩
    have force (s) (p) (pg : p∈D.group s) (q) (qh : q∈H s) (ne : q≠p) : q∈near (D.mate p) := by
      obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg; obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qh
      change lab p=s at ps
      exact (h p pt).2.2.2.2 q qt (by rw [ps]; exact qs) ne
    have cut:=D.visitorBudget H P pu sub (fun _ => Finset.inter_subset_left) nz force cv
    have eqCard : U.card=J.card:=congrArg Finset.card eq
    have pp : P.card≤(pureSigns K f c).card:=Finset.card_le_card Finset.inter_subset_right
    rw [diag,k] at cut
    change _≤edges T M+J.card+_ ∧ _≤edges T M+4*J.card+_
    omega
  · right
    have lt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨uj,eq⟩)
    have cut:=D.diagonalBounds
    rw [diag,k] at cut
    change _≤edges T M+2*J.card ∧ _≤edges T M+6*J.card
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.visitorOrSpare
