import PEqualNP.Research.L_meta_8101.L_meta_8101_NineNormalExclusion
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices

/-- The eight ordinary points left by erasing a single mixed exception. -/
structure EightWindow (c : Bool) where
  D : Finset V
  W : Finset V
  T : Finset V
  B : V → Finset V
  route : V → V
  target : V → V
  points : D.card = 8
  owners : W.card = 4
  tagged : T.card = 4
  inside : T ⊆ D
  side : ∀ x ∈ D, color x = c
  opposite : ∀ w ∈ W, color w = !c
  onTarget : ∀ p ∈ D, color (target p) = !c
  separate : ∀ p ∈ T, target p ∉ W
  unique : Set.InjOn target (T : Set V)
  cap : ∀ z, (near z ∩ D).card ≤ 4
  four : ∀ z, (near z ∩ D).card = 4 → z ∈ W
  two : ∀ p ∈ D, (B p).card ≤ 2
  thin : (D.filter fun x => (B x).card ≤ 1).card ≤ 1
  subset : ∀ p ∈ D, B p ⊆ W
  routes : ∀ p ∈ D, route p ∈ B p
  supply : ∀ w, ((D.filter fun p => route p = w)).card ≤ 3
  localize : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → route p ∈ B q → q ∈ near (target p)
  omission : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → q ∈ near (target p) ∨ ∃ w ∈ B p, w ∉ B q ∧ q ∈ near w

theorem ordinaryWitness (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (broad : Broad K f c j h) (large : 7 ≤ (core K.A K.B c).card)
    {p y} (pd : p ∈ core K.A K.B c) (out : p ∉ vertices K.A K.B h)
    (yc : color y = !c) (yp : y ∈ vertices K.A K.B (f p)) :
    ∃ w ∈ extraOwners K f (!c), p ∈ Split.clients K f c (f w) ∧ (sector K c (f w)).erase p ⊆ near y := by
  classical
  obtain ⟨s,sp,ps,loc⟩ := localizedOwnerDestination K ho pref (coreMem.mp pd).1 yc yp
  have cl : p ∈ Split.clients K f c s := Finset.mem_filter.mpr ⟨pd,ps,y,yc,yp,loc⟩
  rcases Finset.mem_union.mp (Finset.mem_filter.mp sp).1 with sf|su
  · rcases broad.free s sf with rfl|rfl
    · have cover : core K.A K.B c ⊆ sector K c s := fun v vd => Finset.mem_inter.mpr
          ⟨broad.broad vd,mem_sameColor.mpr (coreMem.mp vd).1⟩
      have le := (Finset.card_le_card cover).trans (activeSix K f c s (Finset.card_pos.mpr ⟨p,cl⟩))
      omega
    · exact (out (Finset.mem_inter.mp ps).1).elim
  · obtain ⟨w,wu,rfl⟩ := Finset.mem_image.mp su
    exact ⟨w,wu,cl,loc⟩

theorem ordinaryWindow (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c j h a}
    (small : (core K.A K.B c).card = 9) (big : (core K.A K.B (!c)).card = 9)
    (broad : Broad K f c j h) (ad : a ∈ core K.A K.B c)
    (sole : ∀ q ∈ core K.A K.B c, q ∈ vertices K.A K.B h → q = a) : Nonempty (EightWindow c) := by
  classical
  let D := (core K.A K.B c).erase a
  have dc : D.card = 8 := by dsimp only [D]; rw [Finset.card_erase_of_mem ad,small]
  have clean : Clean K f c D := cleanErase K ho pref five broad sole
  have outside (p) (pd : p ∈ D) : p ∉ vertices K.A K.B h := fun ph =>
    (Finset.mem_erase.mp pd).1 (sole p (clean.sub pd) ph)
  obtain ⟨T,tinc,tc⟩ := Finset.exists_subset_card_eq clean.tags
  have ts : T ⊆ D := tinc.trans Finset.inter_subset_left
  have tt : T ⊆ tagged f c := tinc.trans Finset.inter_subset_right
  let W := extraOwners K f (!c)
  let B := backupsOf K f c
  have wc : W.card = 4 := by
    have sc := (taggedCount ho (!c)).trans five
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    change W.card + _ = _ at diff
    omega
  have choose (p) (pd : p ∈ D) : ∃ y, y ∈ vertices K.A K.B (f p) ∧ color y = !c := by
    obtain ⟨y,hit,opp⟩ := otherOnOwned ho (clean.sub pd)
    exact ⟨y,hit,boolOpposite (Ne.symm opp)⟩
  let y (p : V) := if pd : p ∈ D then (choose p pd).choose else p
  have good (p) (pd : p ∈ D) : y p ∈ vertices K.A K.B (f p) ∧ color (y p) = !c := by
    simpa only [y,dite_eq_left pd] using (choose p pd).choose_spec
  have routed (p) (pd : p ∈ D) := ordinaryWitness K ho pref broad (by omega) (clean.sub pd) (outside p pd) (good p pd).2 (good p pd).1
  let r (p : V) := if pd : p ∈ D then (routed p pd).choose else p
  have spec (p) (pd : p ∈ D) : r p ∈ W ∧ p ∈ Split.clients K f c (f (r p)) ∧ (sector K c (f (r p))).erase p ⊆ near (y p) := by
    simpa only [r,dite_eq_left pd] using (routed p pd).choose_spec
  have matched {p} (pt : p ∈ T) : f (y p) = f p ∧ y p ∈ tagged f (!c) := by
    obtain ⟨m,mc,mp,shape⟩ := tagPartner ho (tt pt)
    obtain ⟨hit,yc⟩ := good p (ts pt)
    rw [shape,Finset.mem_insert,Finset.mem_singleton] at hit
    have ym := hit.resolve_left (fun e => negFlip c (yc.symm.trans ((congrArg color e).trans (coreMem.mp (clean.sub (ts pt))).1)))
    exact ⟨ym ▸ mp,Finset.mem_filter.mpr ⟨mem_sameColor.mpr yc,ym ▸ mp ▸ (Finset.mem_filter.mp (tt pt)).2⟩⟩
  refine ⟨⟨D,W,T,B,r,y,dc,wc,tc,ts,fun _ pd => (coreMem.mp (clean.sub pd)).1,
    fun _ ww => (coreMem.mp (Finset.mem_sdiff.mp ww).1).1,fun p pd => (good p pd).2,
    fun _ pt ww => (Finset.mem_sdiff.mp ww).2 (matched pt).2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p pt q qt eq
    exact sameOwnerInjective ho ((coreMem.mp (clean.sub (ts pt))).1.trans (coreMem.mp (clean.sub (ts qt))).1.symm)
      ((matched pt).1.symm.trans ((congrArg f eq).trans (matched qt).1))
  · exact corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags
  · exact fun z hz => eightFourSecantOwner K ho pref clean.sub clean.rows clean.tags dc.ge hz
  · exact fun p pd => actualBackupWidth K ho (clean.sub pd)
  · apply sparseRowsAtEight K ho pref clean dc.ge (Finset.filter_subset _ _ |>.trans clean.sub)
    · exact fun p hp => clean.rows p (Finset.mem_filter.mp hp).1
    · exact fun _ hp => (Finset.mem_filter.mp hp).2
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
    exact (spec p pd).2.2 (Finset.mem_erase.mpr ⟨Ne.symm pq,Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (coreMem.mp (clean.sub qd)).1⟩⟩)
  · intro p pd q qd pq
    obtain ⟨X,xw,_,att,uses⟩ := clean.rows p pd
    rcases uses q (Finset.mem_erase.mpr ⟨Ne.symm pq,qd⟩) with own|⟨w,wx,qw,miss⟩
    · exact .inl (near_mem.mpr (own (y p) (good p pd).1 (good p pd).2).symm)
    · exact .inr ⟨w,Finset.mem_filter.mpr ⟨xw wx,att w wx⟩,fun back => miss (Finset.mem_filter.mp back).2,qw⟩

theorem squareWindow (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    (sizes : ∀ c, (core K.A K.B c).card = 9) : ∃ c, Nonempty (EightWindow c) := by
  classical
  obtain ⟨j,k,h,fr,fo⟩ := frames K ho pref five false
  have side {c : Bool} {i l} (one : Frame K f c i h) (two : Frame K f (!c) l h)
      (upper : (core K.A K.B c ∩ vertices K.A K.B h).card ≤ 1) : Nonempty (EightWindow c) := by
    obtain ⟨a,ad,ah⟩ := Finset.not_disjoint_iff.mp (mustUseThird K ho pref five one (sizes c).ge (sizes (!c)).le)
    obtain ⟨b,bd,bh⟩ := Finset.not_disjoint_iff.mp (mustUseThird K ho pref five two (sizes (!c)).ge (sizes _).le)
    have br := broadOfMixed K ho one ⟨b,Finset.mem_inter.mpr ⟨bh,mem_sameColor.mpr (coreMem.mp bd).1⟩⟩
    exact ordinaryWindow K ho pref five (sizes _) (sizes _) br ad (fun x xd xh =>
      Finset.card_le_one.mp upper _ (Finset.mem_inter.mpr ⟨xd,xh⟩) _ (Finset.mem_inter.mpr ⟨ad,ah⟩))
  by_cases wide : 2 ≤ (sector K true h).card
  · have br := broadOfMixed K ho fr (Finset.card_pos.mp (by omega : 0 < (sector K true h).card))
    exact ⟨false,side fr fo (mixedMeetsAtMostOne K ho pref five br (sizes false).ge wide)⟩
  · have sub : core K.A K.B true ∩ vertices K.A K.B h ⊆ sector K true h := fun x xh =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp xh).2,mem_sameColor.mpr (coreMem.mp (Finset.mem_inter.mp xh).1).1⟩
    exact ⟨true,side fo fr ((Finset.card_le_card sub).trans (by omega))⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.squareWindow
