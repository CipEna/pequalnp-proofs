import PEqualNP.Research.L_meta_8101.L_meta_8101_P6FrameLocalization
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NinePool
import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenSixCoordinates
namespace Cached8101.NineAxes
open SixCore (core coreMem taggedInCore)
open Restricted
abbrev P := Fin 8
abbrev A := Fin 5
attribute [local irreducible] core vertices near
private theorem sortedSubset {k : Nat} (S : Finset V) (count : S.card = k) (key : V → Nat) :
    ∃ e : Fin k ≃ ↥S, Monotone (fun i => key (e i)) := by
  classical
  let n (p : V) := 42 * key p + p.val
  have inj : Function.Injective n := by
    intro p q eq
    change 42 * key p + p.val = 42 * key q + q.val at eq
    exact Fin.ext (by omega)
  let I := S.image n
  have sz : I.card = k := (Finset.card_image_of_injective S inj).trans count
  let pick : ↥S → ↥I := fun p => ⟨n p,Finset.mem_image_of_mem _ p.property⟩
  have bij : Function.Bijective pick := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro z
    obtain ⟨p,ps,np⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨p,ps⟩,Subtype.ext np⟩
  let f := Equiv.ofBijective pick bij
  let e := (I.orderIsoOfFin sz).toEquiv.trans f.symm
  have val (i) : n (e i) = ((I.orderIsoOfFin sz i).val) := congrArg Subtype.val (f.apply_symm_apply _)
  refine ⟨e,fun i j ij => ?_⟩
  have le := (I.orderIsoOfFin sz).monotone ij
  change ((I.orderIsoOfFin sz i).val) ≤ ((I.orderIsoOfFin sz j).val) at le
  rw [← val,← val] at le
  change 42 * key (e i) + (e i).val.val ≤ 42 * key (e j) + (e j).val.val at le
  change key (e i) ≤ key (e j)
  omega

structure Axes (K : Candidate) (f : V→OperandId 20) (c : Bool) (bit : V→A→Bool) where
  p : P→V
  m : P→V
  u : V
  pt : ∀i,p i∈tagged f (!c)
  mt : ∀i,m i∈tagged f c
  same : ∀i,f (m i)=f (p i)
  injP : Function.Injective p
  single : core K.A K.B c \ tagged f c={u}
  order : Monotone (fun i => PeerSix.score (bit (p i)))

theorem axes (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c} (k : (paired f).card=8) (a : (core K.A K.B c).card=9)
    (bit : V→A→Bool) : Nonempty (Axes K f c bit) := by
  classical
  have sz : (core K.A K.B c \ tagged f c).card=1 := by
    rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  obtain ⟨u,un⟩ := Finset.card_eq_one.mp sz
  obtain ⟨E,ord⟩ := sortedSubset (tagged f (!c)) ((taggedCount ho _).trans k) (fun v => PeerSix.score (bit v))
  let m (i : P) := (tagPartner ho (E i).property).choose
  have ms (i : P) := (tagPartner ho (E i).property).choose_spec
  refine ⟨⟨fun i => (E i).val,m,u,fun i => (E i).property,?_,fun i => (ms i).2.1,fun _ _ eq => E.injective (Subtype.ext eq),un,ord⟩⟩
  intro i
  have tg := (E i).property
  have mc : color (m i)=(!(!c)) := (ms i).1
  have col : color (m i)=c := by simpa only [Bool.not_not] using mc
  exact Finset.mem_filter.mpr ⟨mem_sameColor.mpr col,(ms i).2.1 ▸ (Finset.mem_filter.mp tg).2⟩

variable {K : Candidate} {f : V→OperandId 20} {c} {bit : V→A→Bool} (I : Axes K f c bit)
theorem uMem : I.u∈core K.A K.B c \ tagged f c := I.single ▸ Finset.mem_singleton_self _
theorem uEq {u} (hm : u∈core K.A K.B c \ tagged f c) : u=I.u := Finset.mem_singleton.mp (I.single ▸ hm)
def line (i : Fin 9) : V := if h : i.val<8 then I.m ⟨i.val,h⟩ else I.u
theorem lm (p : P) : line I ⟨p.val,by omega⟩=I.m p := by fin_cases p <;> rfl
theorem lu : line I 8=I.u := rfl
theorem inj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (line I) := by
  intro i j e
  dsimp only [line] at e
  split at e <;> split at e
  · rename_i hi hj
    have fe := (I.same ⟨i.val,hi⟩).symm.trans ((congrArg f e).trans (I.same ⟨j.val,hj⟩))
    have pc (t) := mem_sameColor.mp (Finset.mem_filter.mp (I.pt t)).1
    have pe := sameOwnerInjective ho ((pc _).trans (pc _).symm) fe
    exact Fin.ext (congrArg (fun x : P => x.val) (I.injP pe))
  · exact ((Finset.mem_sdiff.mp (uMem I)).2 (e ▸ I.mt _)).elim
  · exact ((Finset.mem_sdiff.mp (uMem I)).2 (e.symm ▸ I.mt _)).elim
  · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)

theorem lex (hold : A→Finset P) (spec : ∀p i,bit (I.p p) i=true ↔ p∈hold i)
    (p : P) (h : p.val+1<8) (u : A)
    (same : ∀j : A,j<u → (p∈hold j ↔ (⟨p.val+1,h⟩ : P)∈hold j))
    (yes : (⟨p.val+1,h⟩ : P)∈hold u) : p∈hold u := by
  let r : P := ⟨p.val+1,h⟩
  apply (spec p u).mp
  apply PeerSix.sortSound (bit (I.p p)) (bit (I.p r)) u (I.order (a:=p) (b:=r) (by change p.val≤p.val+1; omega)) _ ((spec r u).mpr yes)
  intro j ju
  have e := (spec p j).trans ((same j ju).trans (spec r j).symm)
  cases x : bit (I.p p) j <;> cases y : bit (I.p r) j <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
end Cached8101.NineAxes
#print axioms Cached8101.NineAxes.axes

