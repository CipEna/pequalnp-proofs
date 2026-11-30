import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 3000] fastGuard Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def tab5L (j:Fin 120):List Entry:=(#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨7,769,769⟩,⟨7,769,768⟩,⟨9,193,193⟩,⟨9,193,192⟩],[],[⟨5,769,769⟩,⟨5,769,768⟩,⟨9,49,49⟩,⟨9,49,48⟩],[],[⟨5,193,193⟩,⟨5,193,192⟩,⟨7,49,49⟩,⟨7,49,48⟩],[],[],[],[],[],[],[⟨3,769,769⟩,⟨3,769,768⟩,⟨9,13,13⟩,⟨9,13,12⟩],[],[⟨3,193,193⟩,⟨3,193,192⟩,⟨7,13,13⟩,⟨7,13,12⟩],[],[],[],[],[⟨3,49,49⟩,⟨3,49,48⟩,⟨5,13,13⟩,⟨5,13,12⟩],[],[],[],[⟨7,772,772⟩,⟨7,772,768⟩,⟨9,196,196⟩,⟨9,196,192⟩],[],[⟨5,772,772⟩,⟨5,772,768⟩,⟨9,52,52⟩,⟨9,52,48⟩],[],[⟨5,196,196⟩,⟨5,196,192⟩,⟨7,52,52⟩,⟨7,52,48⟩],[⟨7,784,784⟩,⟨7,784,768⟩,⟨9,208,208⟩,⟨9,208,192⟩],[⟨6,832,832⟩,⟨6,832,768⟩,⟨7,768,768⟩,⟨7,768,512⟩,⟨7,768,256⟩,⟨7,768,0⟩,⟨8,448,448⟩,⟨8,448,192⟩,⟨9,192,192⟩,⟨9,192,128⟩,⟨9,192,64⟩,⟨9,192,0⟩],[⟨5,832,832⟩,⟨5,832,768⟩,⟨9,112,112⟩,⟨9,112,48⟩],[⟨4,784,784⟩,⟨4,784,768⟩,⟨5,768,768⟩,⟨5,768,512⟩,⟨5,768,256⟩,⟨5,768,0⟩,⟨8,304,304⟩,⟨8,304,48⟩,⟨9,48,48⟩,⟨9,48,32⟩,⟨9,48,16⟩,⟨9,48,0⟩],[⟨5,448,448⟩,⟨5,448,192⟩,⟨7,304,304⟩,⟨7,304,48⟩],[⟨4,208,208⟩,⟨4,208,192⟩,⟨5,192,192⟩,⟨5,192,128⟩,⟨5,192,64⟩,⟨5,192,0⟩,⟨6,112,112⟩,⟨6,112,48⟩,⟨7,48,48⟩,⟨7,48,32⟩,⟨7,48,16⟩,⟨7,48,0⟩],[],[],[⟨3,784,784⟩,⟨3,784,768⟩,⟨9,28,28⟩,⟨9,28,12⟩],[],[⟨3,208,208⟩,⟨3,208,192⟩,⟨7,28,28⟩,⟨7,28,12⟩],[⟨3,832,832⟩,⟨3,832,768⟩,⟨9,76,76⟩,⟨9,76,12⟩],[⟨2,772,772⟩,⟨2,772,768⟩,⟨3,768,768⟩,⟨3,768,512⟩,⟨3,768,256⟩,⟨3,768,0⟩,⟨8,268,268⟩,⟨8,268,12⟩,⟨9,12,12⟩,⟨9,12,8⟩,⟨9,12,4⟩,⟨9,12,0⟩],[⟨3,448,448⟩,⟨3,448,192⟩,⟨7,268,268⟩,⟨7,268,12⟩],[⟨2,196,196⟩,⟨2,196,192⟩,⟨3,192,192⟩,⟨3,192,128⟩,⟨3,192,64⟩,⟨3,192,0⟩,⟨6,76,76⟩,⟨6,76,12⟩,⟨7,12,12⟩,⟨7,12,8⟩,⟨7,12,4⟩,⟨7,12,0⟩],[],[],[⟨3,112,112⟩,⟨3,112,48⟩,⟨5,76,76⟩,⟨5,76,12⟩],[⟨3,304,304⟩,⟨3,304,48⟩,⟨5,268,268⟩,⟨5,268,12⟩],[⟨2,52,52⟩,⟨2,52,48⟩,⟨3,48,48⟩,⟨3,48,32⟩,⟨3,48,16⟩,⟨3,48,0⟩,⟨4,28,28⟩,⟨4,28,12⟩,⟨5,12,12⟩,⟨5,12,8⟩,⟨5,12,4⟩,⟨5,12,0⟩],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨1,772,772⟩,⟨1,772,768⟩,⟨9,7,7⟩,⟨9,7,3⟩],[],[⟨1,196,196⟩,⟨1,196,192⟩,⟨7,7,7⟩,⟨7,7,3⟩],[],[],[],[],[⟨1,52,52⟩,⟨1,52,48⟩,⟨5,7,7⟩,⟨5,7,3⟩],[],[],[],[⟨1,784,784⟩,⟨1,784,768⟩,⟨9,19,19⟩,⟨9,19,3⟩],[],[⟨1,208,208⟩,⟨1,208,192⟩,⟨7,19,19⟩,⟨7,19,3⟩],[⟨1,832,832⟩,⟨1,832,768⟩,⟨9,67,67⟩,⟨9,67,3⟩],[⟨0,769,769⟩,⟨0,769,768⟩,⟨1,768,768⟩,⟨1,768,512⟩,⟨1,768,256⟩,⟨1,768,0⟩,⟨8,259,259⟩,⟨8,259,3⟩,⟨9,3,3⟩,⟨9,3,2⟩,⟨9,3,1⟩,⟨9,3,0⟩],[⟨1,448,448⟩,⟨1,448,192⟩,⟨7,259,259⟩,⟨7,259,3⟩],[⟨0,193,193⟩,⟨0,193,192⟩,⟨1,192,192⟩,⟨1,192,128⟩,⟨1,192,64⟩,⟨1,192,0⟩,⟨6,67,67⟩,⟨6,67,3⟩,⟨7,3,3⟩,⟨7,3,2⟩,⟨7,3,1⟩,⟨7,3,0⟩],[],[],[⟨1,112,112⟩,⟨1,112,48⟩,⟨5,67,67⟩,⟨5,67,3⟩],[⟨1,304,304⟩,⟨1,304,48⟩,⟨5,259,259⟩,⟨5,259,3⟩],[⟨0,49,49⟩,⟨0,49,48⟩,⟨1,48,48⟩,⟨1,48,32⟩,⟨1,48,16⟩,⟨1,48,0⟩,⟨4,19,19⟩,⟨4,19,3⟩,⟨5,3,3⟩,⟨5,3,2⟩,⟨5,3,1⟩,⟨5,3,0⟩],[],[],[],[],[],[],[],[],[],[⟨1,28,28⟩,⟨1,28,12⟩,⟨3,19,19⟩,⟨3,19,3⟩],[],[],[],[⟨1,76,76⟩,⟨1,76,12⟩,⟨3,67,67⟩,⟨3,67,3⟩],[⟨1,268,268⟩,⟨1,268,12⟩,⟨3,259,259⟩,⟨3,259,3⟩],[⟨0,13,13⟩,⟨0,13,12⟩,⟨1,12,12⟩,⟨1,12,8⟩,⟨1,12,4⟩,⟨1,12,0⟩,⟨2,7,7⟩,⟨2,7,3⟩,⟨3,3,3⟩,⟨3,3,2⟩,⟨3,3,1⟩,⟨3,3,0⟩],[],[],[],[],[]]:Array (List Entry))[j.val]!
theorem guard5Lv0 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨0+j.val,by omega⟩)) (tab5L ⟨0+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv8 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨8+j.val,by omega⟩)) (tab5L ⟨8+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv16 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨16+j.val,by omega⟩)) (tab5L ⟨16+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv24 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨24+j.val,by omega⟩)) (tab5L ⟨24+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv32 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨32+j.val,by omega⟩)) (tab5L ⟨32+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv40 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨40+j.val,by omega⟩)) (tab5L ⟨40+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv48 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨48+j.val,by omega⟩)) (tab5L ⟨48+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv56 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨56+j.val,by omega⟩)) (tab5L ⟨56+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv64 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨64+j.val,by omega⟩)) (tab5L ⟨64+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv72 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨72+j.val,by omega⟩)) (tab5L ⟨72+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv80 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨80+j.val,by omega⟩)) (tab5L ⟨80+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv88 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨88+j.val,by omega⟩)) (tab5L ⟨88+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv96 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨96+j.val,by omega⟩)) (tab5L ⟨96+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv104 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨104+j.val,by omega⟩)) (tab5L ⟨104+j.val,by omega⟩):=by decide +kernel
theorem guard5Lv112 : ∀j:Fin 8,Guard (oriented 5 false) (mask (m3 ⟨112+j.val,by omega⟩)) (tab5L ⟨112+j.val,by omega⟩):=by decide +kernel
theorem guard5L (j:Fin 120):Guard (oriented 5 false) (mask (m3 j)) (tab5L j):=by
  have use {a b:Fin 120} (v:Guard (oriented 5 false) (mask (m3 a)) (tab5L a)) (h:a.val=b.val):Guard (oriented 5 false) (mask (m3 b)) (tab5L b):=Fin.ext h ▸ v
  by_cases h0:j.val<8
  · exact use (guard5Lv0 ⟨j.val-0,by omega⟩) (by change 0+(j.val-0)=j.val;omega)
  by_cases h8:j.val<16
  · exact use (guard5Lv8 ⟨j.val-8,by omega⟩) (by change 8+(j.val-8)=j.val;omega)
  by_cases h16:j.val<24
  · exact use (guard5Lv16 ⟨j.val-16,by omega⟩) (by change 16+(j.val-16)=j.val;omega)
  by_cases h24:j.val<32
  · exact use (guard5Lv24 ⟨j.val-24,by omega⟩) (by change 24+(j.val-24)=j.val;omega)
  by_cases h32:j.val<40
  · exact use (guard5Lv32 ⟨j.val-32,by omega⟩) (by change 32+(j.val-32)=j.val;omega)
  by_cases h40:j.val<48
  · exact use (guard5Lv40 ⟨j.val-40,by omega⟩) (by change 40+(j.val-40)=j.val;omega)
  by_cases h48:j.val<56
  · exact use (guard5Lv48 ⟨j.val-48,by omega⟩) (by change 48+(j.val-48)=j.val;omega)
  by_cases h56:j.val<64
  · exact use (guard5Lv56 ⟨j.val-56,by omega⟩) (by change 56+(j.val-56)=j.val;omega)
  by_cases h64:j.val<72
  · exact use (guard5Lv64 ⟨j.val-64,by omega⟩) (by change 64+(j.val-64)=j.val;omega)
  by_cases h72:j.val<80
  · exact use (guard5Lv72 ⟨j.val-72,by omega⟩) (by change 72+(j.val-72)=j.val;omega)
  by_cases h80:j.val<88
  · exact use (guard5Lv80 ⟨j.val-80,by omega⟩) (by change 80+(j.val-80)=j.val;omega)
  by_cases h88:j.val<96
  · exact use (guard5Lv88 ⟨j.val-88,by omega⟩) (by change 88+(j.val-88)=j.val;omega)
  by_cases h96:j.val<104
  · exact use (guard5Lv96 ⟨j.val-96,by omega⟩) (by change 96+(j.val-96)=j.val;omega)
  by_cases h104:j.val<112
  · exact use (guard5Lv104 ⟨j.val-104,by omega⟩) (by change 104+(j.val-104)=j.val;omega)
  exact use (guard5Lv112 ⟨j.val-112,by omega⟩) (by change 112+(j.val-112)=j.val;omega)
end Cached8101.Cross.Hall
