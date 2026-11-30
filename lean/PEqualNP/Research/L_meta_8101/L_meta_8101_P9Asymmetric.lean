import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ClearEnergy
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1200000
structure Limits (r d : Nat) (t a b : Nat) : Prop where
  sub : a≤t
  tags : 0<a → t≤r+1
  extra : 0<b → t≤r
  missing : a<t → a+b≤d
  all : 0<t → a+b≤d+1
namespace Cell
theorem asymmetric {T U X Y M A : Finset V} (C : Cell T U X Y M) (ta : T⊆A) (ua : U⊆A)
    {r d : Nat} (row : ∀q∈A,degree M q≤r) (col : ∀m∈M,degree A m≤d) : Limits r d T.card X.card Y.card := by
  classical
  have dis:=Finset.disjoint_left.mpr (fun p (px : p∈X) (py : p∈Y) => Finset.disjoint_left.mp C.apart (C.clearT px) (C.clearU py))
  have each (p) (pt : p∈T) : ((X∪Y).erase p).card≤d := by
    have sub : (X∪Y).erase p⊆A.filter (fun q => q∈near (C.mate p)) := by
      intro q qm
      obtain ⟨ne,qu⟩:=Finset.mem_erase.mp qm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp qu).elim (fun h => ta (C.clearT h)) (fun h => ua (C.clearU h)),C.out p pt q qu ne⟩
    exact (Finset.card_le_card sub).trans (col _ (C.image _ pt))
  refine ⟨Finset.card_le_card C.clearT,?_,?_,?_,?_⟩
  · intro nz; obtain ⟨q,qx⟩:=Finset.card_pos.mp nz
    have le:=(C.atRow (Finset.mem_union_left _ qx)).trans (row q (ta (C.clearT qx)))
    have sz:=Finset.card_erase_add_one (C.clearT qx); omega
  · intro nz; obtain ⟨q,qy⟩:=Finset.card_pos.mp nz
    have le:=(C.atRow (Finset.mem_union_right _ qy)).trans (row q (ua (C.clearU qy)))
    have off : q∉T:=fun h => Finset.disjoint_left.mp C.apart h (C.clearU qy)
    simpa only [Finset.erase_eq_of_notMem off] using le
  · intro lt
    obtain ⟨p,pt,px⟩:=Finset.not_subset.mp (show ¬T⊆X from fun h => (Nat.not_le_of_lt lt) (Finset.card_le_card h))
    have n : p∉X∪Y:=fun h => (Finset.mem_union.mp h).elim px (fun py => Finset.disjoint_left.mp C.apart pt (C.clearU py))
    simpa only [Finset.erase_eq_of_notMem n,Finset.card_union_of_disjoint dis] using each p pt
  · intro pos; obtain ⟨p,pt⟩:=Finset.card_pos.mp pos
    have h:=each p pt; rw [Finset.card_erase_eq_ite,Finset.card_union_of_disjoint dis] at h
    split at h <;> omega
end Cell
structure TwoScores (r d k u z x y w : Nat) : Prop where
  data : ∃t₀ t₁ a₀ a₁ b₀ b₁ : Nat, t₀+t₁=k ∧ b₀+b₁≤u ∧
    Limits r d t₀ a₀ b₀ ∧ Limits r d t₁ a₁ b₁ ∧
    a₀*(t₀-1)+a₁*(t₁-1)≤z ∧ b₀*t₀+b₁*t₁≤y ∧ k≤a₀+a₁+x ∧ u≤b₀+b₁+w

theorem twoScores {A T B M} (D : Palette 2 A T B M) {r d : Nat}
    (row : ∀q∈A,degree B q≤r) (col : ∀m∈B,degree A m≤d) :
    TwoScores r d T.card (A \ T).card (edges T M) (edges T (B \ M)) (edges (A \ T) M) (edges (A \ T) (B \ M)) := by
  let X:=clearOf T (B \ M)
  let Y:=clearOf (A \ T) (B \ M)
  have lim (j : Fin 2) := (D.block j).asymmetric
    ((Finset.filter_subset _ _).trans D.tagA) ((Finset.filter_subset _ _).trans (Finset.sdiff_subset : A \ T⊆A))
    (fun q qm => (Packing.degreeMono D.tagB q).trans (row q qm)) (fun m mm => col m (D.tagB mm))
  have ts:=fiberCard T D.lab; have as':=fiberCard X D.lab; have bs:=fiberCard Y D.lab
  have ys:=Finset.card_le_card (Finset.sdiff_subset : Y⊆A \ T)
  have z₀:=(D.block 0).tightCost; have z₁:=(D.block 1).tightCost
  have xs:=fiberEdges X M D.lab; have es:=fiberEdges Y M D.lab
  have s2 (g : Fin 2→Nat) : (∑j,g j)=g 0+g 1:=by simp [Fin.sum_univ_succ]
  rw [s2] at ts as' bs xs es
  have et:=edgesMono (Finset.sdiff_subset : X⊆T) (Finset.Subset.refl M)
  have eu:=edgesMono (Finset.sdiff_subset : Y⊆A \ T) (Finset.Subset.refl M)
  have a:=missedCost T (B \ M); have b:=missedCost (A \ T) (B \ M)
  refine ⟨(D.t 0).card,(D.t 1).card,(D.a 0).card,(D.a 1).card,(D.b 0).card,(D.b 1).card,ts,bs.le.trans ys,lim 0,lim 1,?_,?_,?_,?_⟩
  · exact (Nat.add_le_add z₀.1 z₁.1).trans (xs.le.trans et)
  · exact (Nat.add_le_add z₀.2 z₁.2).trans (es.le.trans eu)
  · exact a.trans (by change X.card+_≤(fiber X D.lab 0).card+(fiber X D.lab 1).card+_; rw [as'])
  · exact b.trans (by change Y.card+_≤(fiber Y D.lab 0).card+(fiber Y D.lab 1).card+_; rw [bs])

theorem imbalance {r d u z x y w : Nat} (p : TwoScores r d 6 u z x y w)
    (budget : z+x+y+w≤13) (heavy : 4≤z)
    (shape : (r=3 ∧ d=2 ∧ u=3 ∧ x+w≤8 ∧ y+w≤9) ∨ (r=2 ∧ d=3 ∧ u=4 ∧ x+w≤9 ∧ y+w≤8)) :
    (u=3 → y≤x) ∧ (u=4 → y<x) := by
  obtain ⟨t,s,a,b,v,h,sum,un,⟨at',ax,av,ap,ac⟩,⟨bs,bx,bv,bp,bc⟩,zs,ys,xs,ws⟩:=p.data
  have cases : (t=0 ∧ s=6) ∨ (t=1 ∧ s=5) ∨ (t=2 ∧ s=4) ∨
    (t=3 ∧ s=3) ∨ (t=4 ∧ s=2) ∨ (t=5 ∧ s=1) ∨ (t=6 ∧ s=0) := by omega
  rcases shape with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,rfl,_,_⟩ <;>
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at * <;> omega
end Cached8101.Cross
#print axioms Cached8101.Cross.twoScores
#print axioms Cached8101.Cross.imbalance
