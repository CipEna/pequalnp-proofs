import PEqualNP.Research.L_meta_8101.L_meta_8101_NineNormalExclusion
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices

/-- A finite necessary witness for a clean nine-core. The set B p contains
the two actual opposite backup owners for p. -/
structure NineWindow (c : Bool) where
  D : Finset V
  W : Finset V
  T : Finset V
  B : V → Finset V
  route : V → V
  target : V → V
  points : D.card = 9
  owners : W.card = 5
  tagged : T.card = 5
  inside : T ⊆ D
  side : ∀ x ∈ D, color x = c
  opposite : ∀ w ∈ W, color w = !c
  onTarget : ∀ p ∈ D, color (target p) = !c
  separate : ∀ p ∈ T, target p ∉ W
  unique : Set.InjOn target (T : Set V)
  cap : ∀ z, (near z ∩ D).card ≤ 4
  four : ∀ z, (near z ∩ D).card = 4 → z ∈ W
  two : ∀ p ∈ D, (B p).card = 2
  subset : ∀ p ∈ D, B p ⊆ W
  routes : ∀ p ∈ D, route p ∈ B p
  supply : ∀ w, ((D.filter fun p => route p = w)).card ≤ 3
  localize : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → route p ∈ B q → q ∈ near (target p)
  omission : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → q ∈ near (target p) ∨ ∃ w ∈ B p, w ∉ B q ∧ q ∈ near w

theorem windowFromClean (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c}
    (small : (core K.A K.B c).card = 9) (big : (core K.A K.B (!c)).card = 10)
    (om : Split.Omissions K f c) (only : OnlyOwned K f c) : Nonempty (NineWindow c) := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let W := extraOwners K f (!c)
  let B := backupsOf K f c
  have tc : T.card = 5 := (taggedCount ho c).trans five
  have ts : T ⊆ D := taggedInCore ho pref c
  have tags : 4 ≤ (D ∩ T).card := by rw [Finset.inter_eq_right.mpr ts,tc]; decide
  have wc : W.card = 5 := by
    have sc := (taggedCount ho (!c)).trans five
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    change W.card + _ = _ at diff
    omega
  have choose (p) (pd : p ∈ D) : ∃ y, y ∈ vertices K.A K.B (f p) ∧ color y = !c := by
    obtain ⟨y,hit,opp⟩ := otherOnOwned ho pd
    exact ⟨y,hit,boolOpposite (Ne.symm opp)⟩
  let y (p : V) := if pd : p ∈ D then (choose p pd).choose else p
  have good (p) (pd : p ∈ D) : y p ∈ vertices K.A K.B (f p) ∧ color (y p) = !c := by
    simpa only [y,dite_eq_left pd] using (choose p pd).choose_spec
  have routed (p) (pd : p ∈ D) := ownedWitness K ho pref only pd (good p pd).2 (good p pd).1
  let r (p : V) := if pd : p ∈ D then (routed p pd).choose else p
  have spec (p) (pd : p ∈ D) : r p ∈ W ∧ p ∈ Split.clients K f c (f (r p)) ∧ (sector K c (f (r p))).erase p ⊆ near (y p) := by
    simpa only [r,dite_eq_left pd] using (routed p pd).choose_spec
  have matched {p} (pt : p ∈ T) : f (y p) = f p ∧ y p ∈ tagged f (!c) := by
    obtain ⟨m,mc,mp,shape⟩ := tagPartner ho pt
    obtain ⟨hit,yc⟩ := good p (ts pt)
    rw [shape,Finset.mem_insert,Finset.mem_singleton] at hit
    have ym := hit.resolve_left (fun e => negFlip c (yc.symm.trans ((congrArg color e).trans (coreMem.mp (ts pt)).1)))
    exact ⟨ym ▸ mp,Finset.mem_filter.mpr ⟨mem_sameColor.mpr yc,ym ▸ mp ▸ (Finset.mem_filter.mp pt).2⟩⟩
  refine ⟨⟨D,W,T,B,r,y,small,wc,tc,ts,fun _ pd => (coreMem.mp pd).1,
    fun _ ww => (coreMem.mp (Finset.mem_sdiff.mp ww).1).1,fun p pd => (good p pd).2,
    fun _ pt ww => (Finset.mem_sdiff.mp ww).2 (matched pt).2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p pt q qt eq
    exact sameOwnerInjective ho ((coreMem.mp (ts pt)).1.trans (coreMem.mp (ts qt)).1.symm)
      ((matched pt).1.symm.trans ((congrArg f eq).trans (matched qt).1))
  · exact corePencilsAtMostFour K ho pref c Finset.Subset.rfl om tags
  · exact fun z hz => eightFourSecantOwner K ho pref Finset.Subset.rfl om tags (by omega) hz
  · exact fun p pd => Split.nineHasTwoBackups K ho pref om (by change 4 ≤ T.card; omega) pd small.ge
  · exact fun _ _ _ hb => (Finset.mem_filter.mp hb).1
  · intro p pd
    obtain ⟨rw,cl,_⟩ := spec p pd
    exact Finset.mem_filter.mpr ⟨rw,(Finset.mem_inter.mp (Finset.mem_filter.mp cl).2.1).1⟩
  · intro w
    apply (Finset.card_le_card ?_).trans (Split.clientsCapacity K ho c (f w))
    intro p hp
    obtain ⟨pd,pw⟩ := Finset.mem_filter.mp hp
    exact pw ▸ (spec p pd).2.1
  · intro p pd q qd pq rq
    have hit := (Finset.mem_filter.mp rq).2
    exact (spec p pd).2.2 (Finset.mem_erase.mpr ⟨Ne.symm pq,Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (coreMem.mp qd).1⟩⟩)
  · intro p pd q qd pq
    obtain ⟨X,xw,_,att,uses⟩ := om p pd
    rcases uses q (Finset.mem_erase.mpr ⟨Ne.symm pq,qd⟩) with own|⟨w,wx,qw,miss⟩
    · exact .inl (near_mem.mpr (own (y p) (good p pd).1 (good p pd).2).symm)
    · exact .inr ⟨w,Finset.mem_filter.mpr ⟨xw wx,att w wx⟩,fun back => miss (Finset.mem_filter.mp back).2,qw⟩

theorem nineTenWindow (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c}
    (small : (core K.A K.B c).card = 9) (big : (core K.A K.B (!c)).card = 10) : Nonempty (NineWindow c) := by
  classical
  obtain ⟨j,k,h,fr,fo⟩ := frames K ho pref five c
  have sep := nineTenDisjoint K ho pref five fr fo small big
  have br := broadOf K ho fr (fun _ hp _ => Finset.disjoint_left.mp sep hp)
  have only : OnlyOwned K f c := by
    intro s sf
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p pc
    obtain ⟨pd,ps,_⟩ := Finset.mem_filter.mp pc
    rcases fr.free s sf with rfl|rfl
    · have sub : core K.A K.B c ⊆ sector K c s := fun q qd =>
        Finset.mem_inter.mpr ⟨br.broad qd,mem_sameColor.mpr (coreMem.mp qd).1⟩
      have cap := (Finset.card_le_card sub).trans (activeSix K f c s (Finset.card_pos.mpr ⟨p,pc⟩))
      omega
    · exact Finset.disjoint_left.mp sep pd (Finset.mem_inter.mp ps).1
  exact windowFromClean K ho pref five small big (fullOmissionOfDisjoint K ho pref fr sep) only
end Cached8101.Restricted
#print axioms Cached8101.Restricted.nineTenWindow
