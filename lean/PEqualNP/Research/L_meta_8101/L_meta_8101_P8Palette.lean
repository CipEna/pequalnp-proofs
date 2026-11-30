import PEqualNP.Research.L_meta_8101.L_meta_8101_P8SixSparse
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 650000
structure Palette (n : Nat) (A T B M : Finset V) where
  tagA : T⊆A
  tagB : M⊆B
  lab : V→Fin n
  mate : V→V
  mates : ∀p∈T,mate p∈M
  unique : Set.InjOn mate ↑T
  out : ∀p∈T,∀q∈A,(∀u∈B \ M,q∉near u) → lab p=lab q → q≠p → q∈near (mate p)

theorem actualPalette {n : Nat} (hn : 0<n) (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (few : (liveLabels K f c).card≤n) :
    Nonempty (Palette n (core K.A K.B c) (tagged f c) (core K.A K.B (!c)) (tagged f (!c))) := by
  classical
  let J:=liveLabels K f c
  have cnt : Fintype.card ↥J≤n:=by simpa only [Fintype.card_coe] using few
  let idx (s : OperandId 20) : Fin n := if hj : s∈J then ((Fintype.equivFin ↥J) ⟨s,hj⟩).castLE cnt else ⟨0,hn⟩
  have inj {s t} (sj : s∈J) (tj : t∈J) (eq : idx s=idx t) : s=t := by
    simp only [idx,dif_pos sj,dif_pos tj] at eq
    have ve : (Fintype.equivFin ↥J) ⟨s,sj⟩=(Fintype.equivFin ↥J) ⟨t,tj⟩ := Fin.ext (congrArg (fun i : Fin n => i.val) eq)
    have e := (Fintype.equivFin ↥J).injective ve
    exact congrArg Subtype.val e
  obtain ⟨s,info,all⟩:=allCoreLabel K ho pref c
  have sj (p) (h : p∈core K.A K.B c) : s p∈J:=Finset.mem_filter.mpr ⟨(info p h).1,
    fun dis => Finset.disjoint_left.mp dis (info p h).2 h⟩
  have ex (p : V) : ∃m, p∈tagged f c → m∈tagged f (!c) ∧ f m=f p := by
    by_cases pt : p∈tagged f c
    · obtain ⟨m,mc,mp,_⟩:=tagPartner ho pt
      exact ⟨m,fun _ => ⟨Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp pt).2⟩,mp⟩⟩
    · exact ⟨p,fun h => (pt h).elim⟩
  choose m hm using ex
  refine ⟨⟨taggedInCore ho pref _,taggedInCore ho pref _,idx ∘ s,m,
    fun p pt => (hm p pt).1,?_,?_⟩⟩
  · intro i it j jt eq
    have col {v} (t : v∈tagged f c) := mem_sameColor.mp (Finset.mem_filter.mp t).1
    exact sameOwnerInjective ho ((col it).trans (col jt).symm)
      ((hm i it).2.symm.trans ((congrArg f eq).trans (hm j jt).2))
  · intro p pt q qd clear eq ne
    exact all p pt _ (hm p pt).1 (hm p pt).2 q qd clear
      (inj (sj p (taggedInCore ho pref c pt)) (sj q qd) eq) ne

namespace Cell
variable {T U X Y M : Finset V} (C : Cell T U X Y M)
include C in
theorem tightCost : X.card*(T.card-1)≤edges X M ∧ Y.card*T.card≤edges Y M := by
  have colA (q) (qm : q∈X) : T.card-1≤degree M q := by
    have low:=C.atRow (Finset.mem_union_left _ qm)
    have sz:=Finset.card_erase_add_one (C.clearT qm); omega
  have colB (q) (qm : q∈Y) : T.card≤degree M q := by
    have low:=C.atRow (Finset.mem_union_right _ qm)
    have nt : q∉T:=fun t => Finset.disjoint_left.mp C.apart t (C.clearU qm)
    simpa only [Finset.erase_eq_of_notMem nt] using low
  have t:=Finset.sum_le_sum colA
  have u:=Finset.sum_le_sum colB
  rw [Finset.sum_const,smul_eq_mul] at t u
  rw [symmetric X M,symmetric Y M]
  exact ⟨t,u⟩

end Cell
end Cached8101.Cross
#print axioms Cached8101.Cross.actualPalette
