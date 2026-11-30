import PEqualNP.Research.L_meta_8101.L_meta_8101_P8RowProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenLive
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 700000

def twoColorClass (A : Finset V) (lab : V→Fin 2) (j : Fin 2) := A.filter fun x => lab x=j
theorem splitClass (A : Finset V) (lab : V→Fin 2) :
    twoColorClass A lab 0 ∪ twoColorClass A lab 1=A ∧ Disjoint (twoColorClass A lab 0) (twoColorClass A lab 1) := by
  refine ⟨Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_,?_⟩
  · intro p pm
    rcases (by decide : ∀x : Fin 2,x=0 ∨ x=1) (lab p) with z|o
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,z⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,o⟩)
  · apply Finset.disjoint_left.mpr
    intro p a b
    have neq : (0:Fin 2)≠1:=by decide
    exact neq ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)

theorem edgesUnion {A B : Finset V} (D : Finset V) (h : Disjoint A B) :
    edges (A∪B) D=edges A D+edges B D := by
  rw [symmetric (A∪B) D,symmetric A D,symmetric B D]
  exact Finset.sum_union h

theorem splitEdges (A D : Finset V) (lab : V→Fin 2) :
    edges (twoColorClass A lab 0) D+edges (twoColorClass A lab 1) D=edges A D := by
  obtain ⟨e,dis⟩:=splitClass A lab
  exact (edgesUnion D dis).symm.trans (congrArg (fun X => edges X D) e)

structure Profile (z x y w : Nat) : Prop where
  counts : ∃t₀ t₁ a₀ a₁ b₀ b₁ : Nat,
    t₀+t₁=6 ∧ a₀≤t₀ ∧ a₁≤t₁ ∧ b₀+b₁≤3 ∧
    a₀*(t₀-1)+a₁*(t₁-1)≤z ∧ b₀*t₀+b₁*t₁≤y ∧ 6≤a₀+a₁+x ∧ 3≤b₀+b₁+w ∧
    (0<a₀ → t₀≤3) ∧ (0<b₀ → t₀≤2) ∧ (a₀<t₀ → a₀+b₀≤2) ∧ (0<t₀ → a₀+b₀≤3) ∧
    (0<a₁ → t₁≤3) ∧ (0<b₁ → t₁≤2) ∧ (a₁<t₁ → a₁+b₁≤2) ∧ (0<t₁ → a₁+b₁≤3)

theorem options {z x y w} (p : Profile z x y w) (budget : z+x+y+w≤11) (xu : x+w≤6) (yu : y+w≤6) :
    (6≤x) ∨ (2≤y ∧ 5≤x ∧ 1≤w) ∨ (2≤z ∧ 2≤y ∧ 4≤x ∧ 2≤w) := by
  obtain ⟨t,u,a,b,c,d,size,at',bu,cd,zz,yy,xx,ww,az,cz,ta,tc,bz,dz,ub,ud⟩:=p.counts
  have cases : (t=0 ∧ u=6) ∨ (t=1 ∧ u=5) ∨ (t=2 ∧ u=4) ∨
    (t=3 ∧ u=3) ∨ (t=4 ∧ u=2) ∨ (t=5 ∧ u=1) ∨ (t=6 ∧ u=0) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num at * <;> omega

theorem jointZero {z x y w} (p : Profile z x y w) (q : Profile z y x w)
    (budget : z+x+y+w≤11) (xu : x+w≤6) (yu : y+w≤6) : z=0 := by
  have l:=options p budget xu yu
  have r:=options q (by omega) yu xu
  omega

structure Board (A T B M : Finset V) where
  tagA : T⊆A
  tagB : M⊆B
  lab : V→Fin 2
  mate : V→V
  mates : ∀p∈T,mate p∈M
  unique : Set.InjOn mate ↑T
  out : ∀p∈T,∀q∈A,(∀u∈B \ M,q∉near u) → lab p=lab q → q≠p → q∈near (mate p)

theorem actualBoard (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (few : (liveLabels K f c).card≤2) :
    Nonempty (Board (core K.A K.B c) (tagged f c) (core K.A K.B (!c)) (tagged f (!c))) := by
  classical
  let J:=liveLabels K f c
  have cnt : Fintype.card ↥J≤2:=by simpa only [Fintype.card_coe] using few
  let idx (s : OperandId 20) : Fin 2 := if hj : s∈J then ((Fintype.equivFin ↥J) ⟨s,hj⟩).castLE cnt else 0
  have inj {s t} (sj : s∈J) (tj : t∈J) (eq : idx s=idx t) : s=t := by
    simp only [idx,dif_pos sj,dif_pos tj] at eq
    have ve : (Fintype.equivFin ↥J) ⟨s,sj⟩=(Fintype.equivFin ↥J) ⟨t,tj⟩ := Fin.ext (congrArg (fun i : Fin 2 => i.val) eq)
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
end Cached8101.Cross
#print axioms Cached8101.Cross.jointZero
#print axioms Cached8101.Cross.actualBoard
