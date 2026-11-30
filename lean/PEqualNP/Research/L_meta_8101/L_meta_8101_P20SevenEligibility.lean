import PEqualNP.Research.L_meta_8101.L_meta_8101_P20PencilCap
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SevenLookup
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SixCore (core coreMem)
open ProfileRoute (h v)
open FreeRoute (G g)
attribute [local irreducible] vertices near pureSigns core
set_option maxHeartbeats 1400000
noncomputable def peak (K:Candidate) (f:V→OperandId 20) (c:Bool):Nat:=(unpairedCoreSigns K f c).sup (h K f c)
theorem freePair {K f c i j m} (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m}) (w:OperandId 20→Nat):
    (∑s∈freeFor K f c,w s)=w i+w j+w m:=by
  have q:=Finset.sum_sdiff (f:=w) (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (∑s∈mixed K f c,w s)+(∑s∈pureSigns K f c,w s)=_ at q
  rw [pair,Finset.sum_pair ij,one,Finset.sum_singleton] at q;omega

theorem eligibility {K f c i j m} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=7) (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m}):
    let yes:=decide (v K f (!c) m=0);let vm:=v K f c m
    let r:=pureItem R F i;let s:=pureItem R F j;let l:=mixItem R F m
    (0<l.t → yes=true) ∧
    (fringe K f c).card≤weak r.t r.g r.v true+weak s.t s.g s.v true+weak l.t l.g vm yes ∧
    peak K f (!c)≤upper (factors r s l vm) (SqCert17.ba r) (SqCert17.ba s) (SqCert17.ba l) yes:=by
  classical
  dsimp only
  let U:=fringe K f c;let Vv:=v K f c;let opp:=v K f (!c);let T:=F.t;let Gc:=g K f c
  let allow (s:OperandId 20):Bool:=decide (s≠m ∨ opp m=0)
  have clean {s} (dis:Disjoint (vertices K.A K.B s) (fringe K f (!c))):opp s=0:=
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp dis.symm)
  have pureM:m∉pureSigns K f c:=(Finset.mem_sdiff.mp (one ▸ Finset.mem_singleton_self m : m∈mixed K f c)).2
  have sepI:i≠m:=fun z=>pureM (z ▸ (pair ▸ Finset.mem_insert_self .. : i∈pureSigns K f c))
  have sepJ:j≠m:=fun z=>pureM (z ▸ (pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _) : j∈pureSigns K f c))
  have ai:allow i=true:=by simp [allow,sepI]
  have aj:allow j=true:=by simp [allow,sepJ]
  have am:allow m=decide (opp m=0):=by simp [allow]
  refine ⟨?_,?_,?_⟩
  · intro nz;change 0<(F.group m).card at nz
    obtain ⟨p,pm⟩:=Finset.card_pos.mp nz
    obtain ⟨pt,lab⟩:=Finset.mem_filter.mp pm
    change F.label p=m at lab
    have dis:Disjoint (vertices K.A K.B (F.label p)) (fringe K f (!c)):=F.avoids p pt
    rw [lab] at dis;exact decide_eq_true (clean dis)
  · let W(s:OperandId 20):Finset V:=if allow s ∧ (T s≤1 ∨ Gc s≤2) then fringeHeld K f c s else ∅
    have sub:U⊆(freeFor K f c).biUnion W:=by
      intro q qm
      obtain ⟨y,yh,yc⟩:=otherOnOwned ho (Finset.mem_sdiff.mp qm).1
      obtain ⟨s,sm,held,dis,line⟩:=Fringe18.witness K ho pref qm yh yc
      have ok:allow s=true:=by
        apply decide_eq_true
        by_cases eq:s=m;exact Or.inr (eq ▸ clean (dis.mono_right (Finset.subset_insert _ _)));exact Or.inl eq
      have small:T s≤1 ∨ Gc s≤2:=by
        by_cases few:T s≤1;exact Or.inl few
        exact Or.inr (Fringe18.pencilLimit F ho pref (show 2≤F.t s by change 2≤T s;omega) (Fringe18.tagSubset qm line))
      exact Finset.mem_biUnion.mpr ⟨s,sm,by
        rw [show W s=fringeHeld K f c s by simp [W,ok,small]]
        exact Finset.mem_inter.mpr ⟨qm,held⟩⟩
    have cnt (s):(W s).card=weak (T s) (Gc s) (Vv s) (allow s):=by
      by_cases good:allow s ∧ (T s≤1 ∨ Gc s≤2) <;> simp [W,weak,good,ProfileRoute.v,Vv]
    have bound:U.card≤∑s∈freeFor K f c,(W s).card:=(Finset.card_le_card sub).trans Finset.card_biUnion_le
    rw [freePair ij pair one,cnt,cnt,cnt,ai,aj,am] at bound;exact bound
  · let A(s:OperandId 20):=slots (T s) (Gc s) (Vv s) (allow s)
    have cap (s):pencilSlots 7 (T s) (Gc s) (Vv s) (opp s)≤A s:=by
      by_cases same:s=m
      · subst s;by_cases zero:opp m=0 <;> simp [pencilSlots,A,slots,am,zero,Nat.pos_of_ne_zero]
        all_goals split <;> omega
      · have yes:allow s=true:=by simp [allow,same]
        by_cases zero:opp s=0 <;> simp [pencilSlots,A,slots,yes,zero,Nat.pos_of_ne_zero]
        all_goals split <;> omega
    apply le_min
    · apply Finset.sup_le;intro s _;exact (Finset.card_le_card Finset.inter_subset_left).trans_eq ((taggedCount ho _).trans k)
    · apply Finset.sup_le;intro s sm;obtain ⟨q,pm,rfl⟩:=Finset.mem_image.mp sm
      change q∈fringe K f (!(!c)) at pm;rw [Bool.not_not] at pm
      have z:=pencilCount F ho pref pm;rw [k] at z
      have b:=z.trans (Finset.sum_le_sum (s:=freeFor K f c) (fun s _=>cap s))
      rw [freePair ij pair one] at b
      change h K f (!c) (f q)≤slots (T i) (Gc i) (Vv i) true+slots (T j) (Gc j) (Vv j) true+slots (T m) (Gc m) (Vv m) (decide (opp m=0))
      simpa only [A,ai,aj,am] using b
end Cached8101.Cross.BlockBudget.Owners20.Seven
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.eligibility
