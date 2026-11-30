import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 3000] fastGuard Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def tab8R (j:Fin 120):List Entry:=(#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨7,518,518⟩,⟨9,70,70⟩],[⟨6,518,518⟩,⟨8,38,38⟩],[⟨7,38,38⟩],[⟨6,70,70⟩],[],[],[],[],[],[],[],[],[],[⟨3,518,518⟩],[],[⟨3,70,70⟩],[⟨3,38,38⟩],[],[],[],[],[],[],[],[],[],[],[],[⟨7,517,517⟩,⟨9,69,69⟩],[⟨6,517,517⟩,⟨8,37,37⟩],[⟨7,37,37⟩],[⟨6,69,69⟩],[],[],[],[],[],[],[],[],[],[⟨3,517,517⟩],[],[⟨3,69,69⟩],[⟨3,37,37⟩],[],[],[],[],[⟨7,515,515⟩,⟨9,67,67⟩],[⟨6,515,515⟩,⟨8,35,35⟩],[⟨7,35,35⟩],[⟨6,67,67⟩],[],[],[],[],[],[],[],[],[],[⟨3,515,515⟩],[],[⟨3,67,67⟩],[⟨3,35,35⟩],[],[],[],[],[⟨8,7,7⟩],[⟨7,7,7⟩],[],[⟨9,7,7⟩],[],[],[⟨6,7,7⟩],[⟨0,518,518⟩,⟨1,517,517⟩,⟨2,515,515⟩,⟨8,7,7⟩,⟨9,7,7⟩],[⟨7,7,7⟩],[⟨0,70,70⟩,⟨1,69,69⟩,⟨2,67,67⟩,⟨5,7,7⟩,⟨7,7,7⟩],[⟨0,38,38⟩,⟨1,37,37⟩,⟨2,35,35⟩,⟨4,7,7⟩,⟨6,7,7⟩],[⟨6,7,7⟩],[],[],[],[],[],[],[],[],[⟨3,7,7⟩],[],[],[],[],[⟨3,7,7⟩],[],[],[],[⟨3,7,7⟩],[⟨3,7,7⟩],[],[]]:Array (List Entry))[j.val]!
theorem guard8Rv0 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨0+j.val,by omega⟩)) (tab8R ⟨0+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv8 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨8+j.val,by omega⟩)) (tab8R ⟨8+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv16 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨16+j.val,by omega⟩)) (tab8R ⟨16+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv24 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨24+j.val,by omega⟩)) (tab8R ⟨24+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv32 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨32+j.val,by omega⟩)) (tab8R ⟨32+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv40 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨40+j.val,by omega⟩)) (tab8R ⟨40+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv48 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨48+j.val,by omega⟩)) (tab8R ⟨48+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv56 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨56+j.val,by omega⟩)) (tab8R ⟨56+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv64 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨64+j.val,by omega⟩)) (tab8R ⟨64+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv72 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨72+j.val,by omega⟩)) (tab8R ⟨72+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv80 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨80+j.val,by omega⟩)) (tab8R ⟨80+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv88 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨88+j.val,by omega⟩)) (tab8R ⟨88+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv96 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨96+j.val,by omega⟩)) (tab8R ⟨96+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv104 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨104+j.val,by omega⟩)) (tab8R ⟨104+j.val,by omega⟩):=by decide +kernel
theorem guard8Rv112 : ∀j:Fin 8,Guard (oriented 8 true) (mask (m3 ⟨112+j.val,by omega⟩)) (tab8R ⟨112+j.val,by omega⟩):=by decide +kernel
theorem guard8R (j:Fin 120):Guard (oriented 8 true) (mask (m3 j)) (tab8R j):=by
  have use {a b:Fin 120} (v:Guard (oriented 8 true) (mask (m3 a)) (tab8R a)) (h:a.val=b.val):Guard (oriented 8 true) (mask (m3 b)) (tab8R b):=Fin.ext h ▸ v
  by_cases h0:j.val<8
  · exact use (guard8Rv0 ⟨j.val-0,by omega⟩) (by change 0+(j.val-0)=j.val;omega)
  by_cases h8:j.val<16
  · exact use (guard8Rv8 ⟨j.val-8,by omega⟩) (by change 8+(j.val-8)=j.val;omega)
  by_cases h16:j.val<24
  · exact use (guard8Rv16 ⟨j.val-16,by omega⟩) (by change 16+(j.val-16)=j.val;omega)
  by_cases h24:j.val<32
  · exact use (guard8Rv24 ⟨j.val-24,by omega⟩) (by change 24+(j.val-24)=j.val;omega)
  by_cases h32:j.val<40
  · exact use (guard8Rv32 ⟨j.val-32,by omega⟩) (by change 32+(j.val-32)=j.val;omega)
  by_cases h40:j.val<48
  · exact use (guard8Rv40 ⟨j.val-40,by omega⟩) (by change 40+(j.val-40)=j.val;omega)
  by_cases h48:j.val<56
  · exact use (guard8Rv48 ⟨j.val-48,by omega⟩) (by change 48+(j.val-48)=j.val;omega)
  by_cases h56:j.val<64
  · exact use (guard8Rv56 ⟨j.val-56,by omega⟩) (by change 56+(j.val-56)=j.val;omega)
  by_cases h64:j.val<72
  · exact use (guard8Rv64 ⟨j.val-64,by omega⟩) (by change 64+(j.val-64)=j.val;omega)
  by_cases h72:j.val<80
  · exact use (guard8Rv72 ⟨j.val-72,by omega⟩) (by change 72+(j.val-72)=j.val;omega)
  by_cases h80:j.val<88
  · exact use (guard8Rv80 ⟨j.val-80,by omega⟩) (by change 80+(j.val-80)=j.val;omega)
  by_cases h88:j.val<96
  · exact use (guard8Rv88 ⟨j.val-88,by omega⟩) (by change 88+(j.val-88)=j.val;omega)
  by_cases h96:j.val<104
  · exact use (guard8Rv96 ⟨j.val-96,by omega⟩) (by change 96+(j.val-96)=j.val;omega)
  by_cases h104:j.val<112
  · exact use (guard8Rv104 ⟨j.val-104,by omega⟩) (by change 104+(j.val-104)=j.val;omega)
  exact use (guard8Rv112 ⟨j.val-112,by omega⟩) (by change 112+(j.val-112)=j.val;omega)
end Cached8101.Cross.Hall
