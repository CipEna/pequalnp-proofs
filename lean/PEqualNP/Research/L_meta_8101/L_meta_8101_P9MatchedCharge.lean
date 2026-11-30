import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Diagonal
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9LabelOccupancy
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns unusedSigns
set_option maxHeartbeats 900000
noncomputable def incidentOwners (f : V→OperandId 20) (c : Bool) : Finset V :=
  (tagged f c).filter fun p => ∃ m∈tagged f (!c), f p=f m ∧ p∈near m

theorem ownerPacking (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    ∃D : Packing (tagged f c) (tagged f (!c)) (liveLabels K f c ∪ unpairedCoreSigns K f c),
      ∀p∈tagged f c,f (D.mate p)=f p := by
  classical
  let T:=tagged f c
  let M:=tagged f (!c)
  let J:=liveLabels K f c ∪ unpairedCoreSigns K f c
  have ex (p : V) : ∃s m,p∈T → s∈J ∧ p∈vertices K.A K.B s ∧ m∈M ∧ f m=f p ∧
      ∀q∈T,q∈vertices K.A K.B s → q≠p → q∈near m := by
    by_cases pt : p∈T
    · obtain ⟨s,sm,ps,m,mt,eq,loc⟩:=exposedWitness K ho pref (Finset.Subset.refl T) (Finset.empty_subset (sameColor (!c)))
        (fun _ _ y ym => (Finset.notMem_empty y ym).elim) pt
      have sj : s∈J:=by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp sm).1 with fr|ow
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun dis => Finset.disjoint_left.mp dis ps (taggedInCore ho pref c pt)⟩)
        · exact Finset.mem_union_right _ ow
      exact ⟨s,m,fun _ => ⟨sj,ps,mt,eq,loc⟩⟩
    · exact ⟨(0,false),p,fun h => (pt h).elim⟩
  choose lab mate spec using ex
  have mi : Set.InjOn mate ↑T:=by
    intro p pt q qt eq
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have qc:=mem_sameColor.mp (Finset.mem_filter.mp qt).1
    exact sameOwnerInjective ho (pc.trans qc.symm)
      ((spec p pt).2.2.2.1.symm.trans ((congrArg f eq).trans (spec q qt).2.2.2.1))
  exact ⟨⟨lab,mate,fun p pt => (spec p pt).1,fun p pt => (spec p pt).2.2.1,mi,
    fun p pt q qt eq ne => (spec p pt).2.2.2.2 q qt (eq ▸ (spec q qt).2.1) ne⟩,fun p pt => (spec p pt).2.2.2.1⟩

theorem incidentBudget (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    let k:=(paired f).card
    let d:=(incidentOwners f c).card
    let j:=(liveLabels K f c ∪ unpairedCoreSigns K f c).card
    let z:=edges (tagged f c) (tagged f (!c))
    d≤j ∧ k+d≤3*j ∧ 2*k+d≤z+2*j ∧ 4*k+d≤z+6*j := by
  classical
  obtain ⟨D,h⟩:=ownerPacking K ho pref c
  have diag : D.diagonal=incidentOwners f c := by
    ext p
    simp only [Packing.diagonal,incidentOwners,Finset.mem_filter]
    constructor
    · rintro ⟨pt,hit⟩
      exact ⟨pt,D.mate p,D.mates p pt,(h p pt).symm,hit⟩
    · rintro ⟨pt,m,mt,mp,hit⟩
      have mc:=mem_sameColor.mp (Finset.mem_filter.mp mt).1
      have qc:=mem_sameColor.mp (Finset.mem_filter.mp (D.mates p pt)).1
      exact ⟨pt,(sameOwnerInjective ho (mc.trans qc.symm) (mp.symm.trans (h p pt).symm)) ▸ hit⟩
  have z:=D.diagonalBounds
  rw [diag,taggedCount ho] at z; exact z
end Cached8101.Cross
#print axioms Cached8101.Cross.incidentBudget

