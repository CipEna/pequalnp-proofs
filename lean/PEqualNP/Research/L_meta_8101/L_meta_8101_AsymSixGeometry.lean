import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSixIndex
namespace Cached8101.AsymSix
open SixCore (core coreMem taggedInCore)
variable {K : Candidate} {f : V → OperandId 20} {c : Bool} {e : Nat} (I : Index K f c e)
attribute [local irreducible] core vertices

abbrev g (d : Bool) (p r : Nat) := I.v d p ∈ vertices K.A K.B (I.label r)
abbrev edge (p q : Nat) := plane.Adj (I.v false p) (I.v true q)
abbrev adj (d : Bool) (p q : Nat) := plane.Adj (I.v d p) (I.v (!d) q)
abbrev pure (d : Bool) (r : Nat) := I.label r ∈ pureSigns K f (shore c d)
abbrev ph (d : Bool) (p r : Nat) := pure I d r ∧ g I d p r
def loc (d : Bool) (p r : Nat) := g I d p r ∧ (p < 6 →
  ¬ g I (!d) p r ∧ ∀ q, q < count e d → q ≠ p → g I d q r → adj I d q p)
def omitAt (d : Bool) (p q r : Nat) := g I d p r ∧ ¬g I d q r ∧
  ∀ y, y < count e (!d) → g I (!d) y r → adj I d q y
def own (d : Bool) (p q : Nat) := ∀ y, y < count e (!d) →
  I.v (!d) y ∈ vertices K.A K.B (f (I.v d p)) → adj I d q y

theorem baseSix (d : Bool) {p e : Nat} (hp : p < 6) : p < count e d := by cases d <;> simp_all [count] <;> omega
theorem vcol (d p) (hp : p < count e d) : color (I.v d p) = shore c d := (coreMem.mp (I.inside d p hp)).1
theorem diff (d p y) (hp : p < count e d) (hy : y < count e (!d)) : color (I.v d p) ≠ color (I.v (!d) y) := by
  rw [vcol I d p hp,vcol I (!d) y hy,shoreNot]
  exact Ne.symm (negFlip _)

theorem rect (p q x y) (hp : p < 6+e) (hq : q < 6+e) (hx : x < 6) (hy : y < 6) (pq : p ≠ q) (xy : x ≠ y)
    (a : edge I p x) (b : edge I p y) (u : edge I q x) (v : edge I q y) : False := by
  have ne : I.v false p ≠ I.v false q := fun eq => pq (I.inj false p q hp hq eq)
  exact xy (I.inj true x y hx hy (Finset.card_le_one.mp (commonSmall _ _ ne)
    _ (Finset.mem_inter.mpr ⟨near_mem.mpr a,near_mem.mpr u⟩)
    _ (Finset.mem_inter.mpr ⟨near_mem.mpr b,near_mem.mpr v⟩)))

theorem extraMem (ho : ∀ v, Owns K.A K.B v (f v)) (i p) (hi : i < e) (hp : p < 6+e) :
    g I false p (4+i) ↔ p = 6+i := by
  have he : 6+i < count e false := by change 6+i < 6+e; omega
  unfold g
  rw [I.largeExtra i hi]
  refine ⟨fun hit => I.inj false p _ hp he ((ho _).2 _ hit ((vcol I false p hp).trans (vcol I false _ he).symm)),?_⟩
  rintro rfl; exact (ho _).1

theorem pureAbs (d r y) (hy : y < count e (!d)) (h : pure I d r) : ¬g I (!d) y r := by
  intro hit
  have cl := mem_sameColor.mp ((Finset.mem_filter.mp h).2.2 hit)
  rw [vcol I (!d) y hy,shoreNot] at cl
  exact negFlip _ cl

theorem pureHit (ho : ∀ v, Owns K.A K.B v (f v)) (d p) (hp : p < count e d) :
    ∃ r < 4, ph I d p r := by
  obtain ⟨s,sp,_,ps⟩ := corePureSign K ho (I.inside d p hp)
  obtain ⟨r,hr,rs⟩ := I.unused s (Finset.mem_filter.mp sp).1
  subst s
  exact ⟨r,hr,sp,(Finset.mem_inter.mp ps).1⟩

theorem destination (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (d p) (hp : p < count e d) {s} (hit : I.v d p ∈ vertices K.A K.B s) (other : s ≠ f (I.v d p)) :
    ∃ r < lanes e d, I.label r = s := by
  rcases Finset.mem_union.mp (backupSignDestination K ho pref (vcol I d p hp) hit other) with free|ext
  · obtain ⟨r,hr,rs⟩ := I.unused s (Finset.mem_sdiff.mp free).1
    exact ⟨r,by cases d <;> simp_all [lanes] <;> omega,rs⟩
  · exact I.destinations _ _ ext

theorem someLoc (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (d p) (hp : p < count e d) : ∃ r < lanes e d, loc I d p r := by
  classical
  by_cases pt : p < 6
  · let x := I.v d p
    let y := I.v (!d) p
    have yp : y ∈ vertices K.A K.B (f x) := (I.pairedVertex d p pt) ▸ (ho y).1
    have yc : color y ≠ color x := (diff I d p p hp (baseSix _ pt)).symm
    obtain ⟨s,ps,dis,localize⟩ := backup K.disjoint K.width K.covers x {y}
      (fun z zh => Finset.mem_singleton.mp zh ▸ yc)
    have miss : y ∉ vertices K.A K.B s := fun hit => Finset.disjoint_left.mp dis hit (Finset.mem_singleton_self _)
    obtain ⟨r,hr,rs⟩ := destination I ho pref d p hp (mem_positions.mp ps) (fun eq => miss (eq ▸ yp))
    subst s
    refine ⟨r,hr,mem_positions.mp ps,fun _ => ⟨miss,?_⟩⟩
    intro q hq qp hit
    obtain ⟨z,zy,adj⟩ := localize (I.v d q) hit
      ((vcol I d q hq).trans (vcol I d p hp).symm) (fun eq => qp (I.inj d q p hq hp eq))
    have zy' : z = y := Finset.mem_singleton.mp zy
    rw [zy'] at adj
    exact adj
  · obtain ⟨r,hr,_,hit⟩ := pureHit I ho d p hp
    exact ⟨r,by cases d <;> simp_all [lanes] <;> omega,hit,fun h => (pt h).elim⟩

theorem row (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (d p q) (hp : p < count e d) (hq : q < count e d) (pq : p ≠ q) :
    own I d p q ∨ ∃ r < lanes e d, omitAt I d p q r := by
  classical
  let a := I.v d p
  let b := I.v d q
  have need : a ∈ nearCover b := mem_nearCover.mpr (.inl ⟨(vcol I d p hp).trans (vcol I d q hq).symm,
    fun eq => pq (I.inj d p q hp hq eq)⟩)
  obtain ⟨s,ps,cover⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) need
  have miss : b ∉ vertices K.A K.B s := fun hit => by have h := mem_nearCover.mp (cover hit); simp at h
  have sees : ∀ y, y < count e (!d) → I.v (!d) y ∈ vertices K.A K.B s → adj I d q y := by
    intro y hy ys
    exact (mem_nearCover.mp (cover ys)).resolve_left (fun same => diff I d q y hq hy same.1.symm)
  by_cases isOwn : s = f a
  · subst s; exact .inl sees
  · obtain ⟨r,hr,rs⟩ := destination I ho pref d p hp (mem_positions.mp ps) isOwn
    subst s
    exact .inr ⟨r,hr,mem_positions.mp ps,miss,sees⟩

theorem tagOwn (ho : ∀ v, Owns K.A K.B v (f v)) (d p q) (pt : p < 6) (h : own I d p q) : adj I d q p :=
  h p (baseSix _ pt) ((I.pairedVertex d p pt) ▸ (ho _).1)
theorem extraOwn (i q y) (hi : i < e) (hy : y < 6) (h : own I false (6+i) q) (hit : g I true y (4+i)) : edge I q y := by
  apply h y hy
  change I.v true y ∈ vertices K.A K.B (f (I.v false (6+i)))
  simpa only [g,I.largeExtra i hi] using hit
end Cached8101.AsymSix
#print axioms Cached8101.AsymSix.row

