import PEqualNP.Research.L_meta_8101.L_meta_8101_P13WedgeCost
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1500000
theorem reflectEdge {v w:V} (h:v∈near w):w∈near v:=near_mem.mpr (near_mem.mp h).symm
theorem wedgeFrame {c} {u p q l m:V} (up:u≠p) (uq:u≠q) (pq:p≠q) (lm:l≠m)
    (uc:color u=c) (pc:color p=c) (qc:color q=c) (lc:color l=(!c)) (mc:color m=(!c))
    (ul:u∈near l) (um:u∈near m) (pl:p∈near l) (qm:q∈near m)
    (pn:p∉near m) (qn:q∉near l):
    ∃L,TriangleFrame c {u,p,q} L ∧ l∈L ∧ m∈L:=by
  classical
  obtain ⟨j,jm⟩:=planeMeet p q pq (pc.trans qc.symm)
  obtain ⟨jl,jr⟩:=Finset.mem_inter.mp jm
  have pj:=reflectEdge jl;have qj:=reflectEdge jr
  have lj:l≠j:=fun eq=>qn (eq ▸ qj)
  have mj:m≠j:=fun eq=>pn (eq ▸ pj)
  have uj:u∉near j:=by
    intro inc
    have le:=commonSmall l j lj
    have one:=Finset.card_le_one.mp le u (Finset.mem_inter.mpr ⟨ul,inc⟩) p (Finset.mem_inter.mpr ⟨pl,pj⟩)
    exact up one
  have jc:color j=(!c):=by
    have h:color j≠color p:=(colorsDiffer (near_mem.mp jl)).symm
    cases c <;> cases e:color j <;> simp_all
  have du (S:Finset V) (v:V):degree S v=(S.filter fun z=>z∈near v).card:=rfl
  have nu:j∉near u:=fun h=>uj (reflectEdge h)
  have np:m∉near p:=fun h=>pn (reflectEdge h)
  have nq:l∉near q:=fun h=>qn (reflectEdge h)
  refine ⟨{l,m,j},⟨?_,?_,by simp [up,uq,pq],by simp [lm,lj,mj],?_,?_⟩,by simp,by simp⟩
  · intro v vm;simp only [Finset.mem_insert,Finset.mem_singleton] at vm
    rcases vm with rfl|rfl|rfl <;> apply mem_sameColor.mpr <;> assumption
  · intro v vm;simp only [Finset.mem_insert,Finset.mem_singleton] at vm
    rcases vm with rfl|rfl|rfl <;> apply mem_sameColor.mpr <;> assumption
  · intro v vm;simp only [Finset.mem_insert,Finset.mem_singleton] at vm
    rcases vm with rfl|rfl|rfl <;> simp [du,Finset.filter_insert,Finset.filter_singleton,reflectEdge ul,reflectEdge um,reflectEdge pl,reflectEdge qm,jl,jr,nu,np,nq,lm,lj,mj]
  · intro v vm;simp only [Finset.mem_insert,Finset.mem_singleton] at vm
    rcases vm with rfl|rfl|rfl <;> simp [du,Finset.filter_insert,Finset.filter_singleton,ul,um,pl,qm,pj,qj,pn,qn,uj,up,uq,pq]
end Cached8101.Cross
#print axioms Cached8101.Cross.wedgeFrame

