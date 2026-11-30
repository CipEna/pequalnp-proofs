import PEqualNP.Research.L_meta_8101.L_meta_8101_P14View
namespace Cached8101.Cross.Hall
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 230000

theorem preTagged {K:Candidate} {f d} {v:I→V} (onto:Finset.univ.image v=core K.A K.B d):
    Finset.univ\pre v (fringe K f d)=pre v (tagged f d):=by
  ext j;simp [fringe,valIn onto j]
theorem preFringeSize {K:Candidate} {f d} {v:I→V} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (count:(paired f).card=7) (inj:Function.Injective v) (onto:Finset.univ.image v=core K.A K.B d)
    (n:(core K.A K.B d).card=10):(pre v (fringe K f d)).card=3:=by
  unfold fringe
  rw [cardPre inj onto (D:=core K.A K.B d \ tagged f d) Finset.sdiff_subset,
    Finset.card_sdiff_of_subset (taggedInCore ho pref d),taggedCount ho d,count,n]
theorem preMixedSub {K:Candidate} {f d i} {v:I→V} (onto:Finset.univ.image v=core K.A K.B d):
    pre v (tagged f d∩vertices K.A K.B i)⊆Finset.univ\pre v (fringe K f d):=by
  rw [preTagged (d:=d) (f:=f) onto];intro j jm;exact inPre.mpr (Finset.mem_inter.mp (inPre.mp jm)).1
theorem preMixedLive {K:Candidate} {f d i} {v:I→V} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (inj:Function.Injective v) (onto:Finset.univ.image v=core K.A K.B d)
    (nonempty:(tagged f d∩vertices K.A K.B i).Nonempty):(pre v (tagged f d∩vertices K.A K.B i)).Nonempty:=by
  obtain ⟨p,pm⟩:=nonempty
  obtain ⟨pt,pv⟩:=Finset.mem_inter.mp pm
  have mem:p∈Finset.univ.image v:=onto ▸ taggedInCore ho pref d pt
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
  exact ⟨j,inPre.mpr (Finset.mem_inter.mpr ⟨pt,pv⟩)⟩
end Cached8101.Cross.Hall

