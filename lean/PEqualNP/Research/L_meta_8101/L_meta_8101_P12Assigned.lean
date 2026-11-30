import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ClearEnergy
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 800000

/-- Tagged vertices assigned to physical signed operands. Every clear
vertex forces an incidence to every other assignee's actual mate. -/
structure Assigned (T M : Finset V) (J : Finset (OperandId 20)) where
  C : Finset V
  clean : C⊆T
  lab : V→OperandId 20
  inside : ∀p∈T,lab p∈J
  mate : V→V
  inj : Set.InjOn mate ↑T
  onto : T.image mate=M
  force : ∀q∈C,∀p∈T,lab q=lab p → q≠p → q∈near (mate p)

namespace Assigned
variable {T M J} (D : Assigned T M J)
def group (s : OperandId 20) := T.filter fun p=>D.lab p=s
def clearGroup (s : OperandId 20) := D.C.filter fun p=>D.lab p=s
abbrev n (s) := (D.group s).card
abbrev a (s) := (D.clearGroup s).card
theorem sub (s) : D.clearGroup s⊆D.group s:=Finset.filter_subset_filter _ D.clean
theorem le (s) : D.a s≤D.n s:=Finset.card_le_card (D.sub s)

theorem fold (u v : OperandId 20→Nat) :
    (∑p∈T,if p∈D.C then u (D.lab p) else v (D.lab p))=
      ∑s∈J,(D.a s*u s+(D.n s-D.a s)*v s):=by
  classical
  have map : (T:Set V).MapsTo D.lab ↑J:=D.inside
  rw [←Finset.sum_fiberwise_of_maps_to map]
  apply Finset.sum_congr rfl; intro s sj
  let G:=D.group s; let A:=D.clearGroup s
  have ca : A⊆G:=D.sub s
  have inA (p) (pm:p∈A) : (if p∈D.C then u (D.lab p) else v (D.lab p))=u s:=by
    obtain ⟨pc,eq⟩:=Finset.mem_filter.mp pm
    rw [ite_eq_left pc,eq]
  have other (p) (pm:p∈G\A) : (if p∈D.C then u (D.lab p) else v (D.lab p))=v s:=by
    obtain ⟨pg,pn⟩:=Finset.mem_sdiff.mp pm; have eq:=(Finset.mem_filter.mp pg).2
    have pc : p∉D.C:=fun h=>pn (Finset.mem_filter.mpr ⟨h,eq⟩)
    rw [ite_eq_right pc,eq]
  change (∑p∈G,_) = _
  rw [←Finset.sum_sdiff ca,Finset.sum_congr rfl other,Finset.sum_congr rfl inA,
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,Finset.card_sdiff_of_subset ca,Nat.add_comm]

theorem counts : (∑s∈J,D.n s)=T.card ∧ (∑s∈J,D.a s)=D.C.card:=by
  classical
  have map : (T:Set V).MapsTo D.lab ↑J:=D.inside
  have map' : (D.C:Set V).MapsTo D.lab ↑J:=fun _ pm=>D.inside _ (D.clean pm)
  exact ⟨by simpa [n,group] using Finset.sum_fiberwise_of_maps_to map (fun _=> (1:Nat)),
    by simpa [a,clearGroup] using Finset.sum_fiberwise_of_maps_to map' (fun _=> (1:Nat))⟩

def rmin (p : V) := if p∈D.C then D.n (D.lab p)-1 else 0
def cmin (p : V) := if p∈D.C then D.a (D.lab p)-1 else D.a (D.lab p)
theorem rowMin (q) (qt:q∈T) : D.rmin q≤degree M q:=by
  classical
  unfold rmin
  split
  · rename_i qc
    let X:=(D.group (D.lab q)).erase q
    have xg : X⊆T:=(Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    have img : X.image D.mate⊆M.filter (fun m=>m∈near q):=by
      intro m hm
      obtain ⟨p,px,rfl⟩:=Finset.mem_image.mp hm
      obtain ⟨ne,pg⟩:=Finset.mem_erase.mp px
      have mt : D.mate p∈M:=D.onto.le (Finset.mem_image_of_mem D.mate (xg px))
      exact Finset.mem_filter.mpr ⟨mt,near_mem.mpr (near_mem.mp (D.force q qc p (xg px)
        (Finset.mem_filter.mp pg).2.symm ne.symm)).symm⟩
    have sz:=Finset.card_le_card img; rw [Finset.card_image_of_injOn (D.inj.mono xg)] at sz
    have eq:=Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨qt,rfl⟩ : q∈D.group (D.lab q))
    change X.card+1=D.n (D.lab q) at eq; exact (show D.n (D.lab q)-1≤X.card by omega).trans sz
  · exact Nat.zero_le _
theorem colMin (p) (pt:p∈T) : D.cmin p≤degree T (D.mate p):=by
  classical
  let A:=D.clearGroup (D.lab p)
  have sub : A.erase p⊆T.filter (fun q=>q∈near (D.mate p)):=by
    intro q qm; obtain ⟨ne,qa⟩:=Finset.mem_erase.mp qm; obtain ⟨qc,eq⟩:=Finset.mem_filter.mp qa
    exact Finset.mem_filter.mpr ⟨D.clean qc,D.force q qc p pt eq ne⟩
  have le:=Finset.card_le_card sub
  change (A.erase p).card≤degree T (D.mate p) at le
  have mem : p∈A ↔ p∈D.C:=by simp [A,clearGroup]
  simpa only [cmin,Finset.card_erase_eq_ite,mem,A,a] using le
end Assigned
end Cached8101.Cross
#print axioms Cached8101.Cross.Assigned.colMin
