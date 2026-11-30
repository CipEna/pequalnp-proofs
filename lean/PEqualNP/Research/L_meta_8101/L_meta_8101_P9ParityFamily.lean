import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneCode
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 650000
/-- The exceptional lines of every point set form an even-incidence family.
The count here is local at each point, for either parity of the point set. -/
theorem evenExceptionDegree {A : Finset V} {c x} (ap : A⊆sameColor c) (xc : color x=c) :
    Even (degree (exceptions A c) x) := by
  classical
  let N:=near x
  have col (y) (hn : y∈N) : color y=(!c) := by
    simpa only [xc] using boolOpposite (colorsDiffer (near_mem.mp hn))
  have eq : near x ∩ exceptions A c=N.filter (fun y => degree A y%2≠A.card%2) := by
    ext y
    simp only [Finset.mem_inter,exceptions,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,mem_sameColor.mpr (col y h.1),h.2⟩
  rw [←intersections,eq]
  have h:=throughPoint ap xc
  have ident (y) (_ : y∈N) : degree A y=2*(degree A y/2)+(if degree A y%2=1 then 1 else 0) := by split <;> omega
  have sum:=Finset.sum_congr rfl ident
  change edges A N=_ at sum
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter] at sum
  have oddSum : (N.filter (fun y => degree A y%2=1)).card%2=A.card%2 := by
    change edges A N=_ at h; split at h <;> omega
  have n : N.card=5:=nearFive x
  have part:=Finset.card_filter_add_card_filter_not (s:=N) (fun y => degree A y%2=1)
  rw [Nat.even_iff]
  by_cases a : A.card%2=1
  · change (N.filter (fun y => degree A y%2=1)).card+(N.filter (fun y => ¬degree A y%2=1)).card=N.card at part
    let O:=N.filter (fun y => degree A y%2=1)
    let F:=N.filter (fun y => degree A y%2≠1)
    change O.card+F.card=N.card at part
    change O.card%2=A.card%2 at oddSum
    rw [a]
    change F.card%2=0
    omega
  · have side : N.filter (fun y => degree A y%2≠A.card%2)=N.filter (fun y => degree A y%2=1) := by
      ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨yn,h⟩ <;> exact ⟨yn,by omega⟩
    rw [side,oddSum]; omega

def hubs (E : Finset V) (c : Bool) := (sameColor c).filter fun x => degree E x=4
/-- In a weight-eight even-incidence family there are two fourfold
points; each member passes through exactly one of them. -/
theorem twoHubs {E : Finset V} {c : Bool} (ec : E⊆sameColor (!c)) (eight : E.card=8)
    (even : ∀x,color x=c → Even (degree E x)) :
    (hubs E c).card=2 ∧ (∀y∈E,degree (hubs E c) y=1) := by
  classical
  let X:=sameColor c
  have par (x) (xm : x∈X) := even x (mem_sameColor.mp xm)
  have spec (x) (xm : x∈X) : degree E x=0 ∨ degree E x=2 ∨ degree E x=4 := by
    have lo:=maxDegree E x
    have h:=Nat.even_iff.mp (par x xm)
    omega
  have lin (x) (xm : x∈X) : 2*(degree E x).choose 2=degree E x+8*(if degree E x=4 then 1 else 0) := by
    rcases spec x xm with eq|eq|eq <;> rw [eq] <;> decide
  have sum:=Finset.sum_congr rfl lin
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter] at sum
  change 2*pairSum E X=edges E X+8*(hubs E c).card at sum
  have ep : edges E X=5*E.card:=by simpa only [Bool.not_not] using total ec
  have pp : pairSum E X=E.card.choose 2:=by simpa only [Bool.not_not] using totalPairs ec
  rw [eight] at ep pp; change pairSum E X=28 at pp
  refine ⟨by omega,?_⟩
  intro y ym
  have yc:=mem_sameColor.mp (ec ym)
  have nxc {x} (xy : x∈near y) : x∈X := by
    exact mem_sameColor.mpr (by simpa only [yc,Bool.not_not] using boolOpposite (colorsDiffer (near_mem.mp xy)))
  have per (x) (xy : x∈near y) : degree E x=2+2*(if degree E x=4 then 1 else 0) := by
    have pos : 0<degree E x:=Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨ym,near_mem.mpr (near_mem.mp xy).symm⟩⟩
    rcases spec x (nxc xy) with eq|eq|eq
    · omega
    · simp [eq]
    · simp [eq]
  have line:=Finset.sum_congr rfl per
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter,Finset.sum_const,smul_eq_mul,nearFive] at line
  change edges E (near y)=5*2+2*_ at line
  have p:=throughPoint ec yc
  rw [eight,if_pos ym] at p
  have eq : near y ∩ hubs E c=(near y).filter (fun x => degree E x=4) := by
    ext x; simp only [hubs,Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,nxc h.1,h.2⟩⟩
  rw [←intersections,eq]; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.evenExceptionDegree
#print axioms Cached8101.Cross.twoHubs

