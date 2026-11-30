import PEqualNP.Research.L_meta_8101.L_meta_8101_P14PairNumeric
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Guard3L
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Guard3R
namespace Cached8101.Cross.Hall
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
def Pair3 (i j:Fin 120):Prop:=checkPair (oriented 3 false) (tab3L j) (tab3R i) (m3 i) (m3 j)
instance (i j):Decidable (Pair3 i j):=by unfold Pair3;infer_instance
theorem pair3v0:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨0+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v5:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨5+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v10:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨10+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v15:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨15+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v20:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨20+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v25:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨25+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v30:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨30+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v35:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨35+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v40:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨40+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v45:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨45+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v50:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨50+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v55:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨55+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v60:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨60+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v65:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨65+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v70:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨70+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v75:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨75+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v80:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨80+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v85:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨85+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v90:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨90+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v95:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨95+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v100:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨100+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v105:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨105+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v110:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨110+i.val,by omega⟩ j:=by decide +kernel
theorem pair3v115:∀i:Fin 5,∀j:Fin 120,Pair3 ⟨115+i.val,by omega⟩ j:=by decide +kernel
theorem pairs3 (i j:Fin 120):Pair3 i j:=by
  have use {a b:Fin 120} (p:Pair3 a j) (eq:a.val=b.val):Pair3 b j:=Fin.ext eq ▸ p
  by_cases h0:i.val<5
  · exact use (pair3v0 ⟨i.val-0,by omega⟩ j) (by change 0+(i.val-0)=i.val;omega)
  by_cases h5:i.val<10
  · exact use (pair3v5 ⟨i.val-5,by omega⟩ j) (by change 5+(i.val-5)=i.val;omega)
  by_cases h10:i.val<15
  · exact use (pair3v10 ⟨i.val-10,by omega⟩ j) (by change 10+(i.val-10)=i.val;omega)
  by_cases h15:i.val<20
  · exact use (pair3v15 ⟨i.val-15,by omega⟩ j) (by change 15+(i.val-15)=i.val;omega)
  by_cases h20:i.val<25
  · exact use (pair3v20 ⟨i.val-20,by omega⟩ j) (by change 20+(i.val-20)=i.val;omega)
  by_cases h25:i.val<30
  · exact use (pair3v25 ⟨i.val-25,by omega⟩ j) (by change 25+(i.val-25)=i.val;omega)
  by_cases h30:i.val<35
  · exact use (pair3v30 ⟨i.val-30,by omega⟩ j) (by change 30+(i.val-30)=i.val;omega)
  by_cases h35:i.val<40
  · exact use (pair3v35 ⟨i.val-35,by omega⟩ j) (by change 35+(i.val-35)=i.val;omega)
  by_cases h40:i.val<45
  · exact use (pair3v40 ⟨i.val-40,by omega⟩ j) (by change 40+(i.val-40)=i.val;omega)
  by_cases h45:i.val<50
  · exact use (pair3v45 ⟨i.val-45,by omega⟩ j) (by change 45+(i.val-45)=i.val;omega)
  by_cases h50:i.val<55
  · exact use (pair3v50 ⟨i.val-50,by omega⟩ j) (by change 50+(i.val-50)=i.val;omega)
  by_cases h55:i.val<60
  · exact use (pair3v55 ⟨i.val-55,by omega⟩ j) (by change 55+(i.val-55)=i.val;omega)
  by_cases h60:i.val<65
  · exact use (pair3v60 ⟨i.val-60,by omega⟩ j) (by change 60+(i.val-60)=i.val;omega)
  by_cases h65:i.val<70
  · exact use (pair3v65 ⟨i.val-65,by omega⟩ j) (by change 65+(i.val-65)=i.val;omega)
  by_cases h70:i.val<75
  · exact use (pair3v70 ⟨i.val-70,by omega⟩ j) (by change 70+(i.val-70)=i.val;omega)
  by_cases h75:i.val<80
  · exact use (pair3v75 ⟨i.val-75,by omega⟩ j) (by change 75+(i.val-75)=i.val;omega)
  by_cases h80:i.val<85
  · exact use (pair3v80 ⟨i.val-80,by omega⟩ j) (by change 80+(i.val-80)=i.val;omega)
  by_cases h85:i.val<90
  · exact use (pair3v85 ⟨i.val-85,by omega⟩ j) (by change 85+(i.val-85)=i.val;omega)
  by_cases h90:i.val<95
  · exact use (pair3v90 ⟨i.val-90,by omega⟩ j) (by change 90+(i.val-90)=i.val;omega)
  by_cases h95:i.val<100
  · exact use (pair3v95 ⟨i.val-95,by omega⟩ j) (by change 95+(i.val-95)=i.val;omega)
  by_cases h100:i.val<105
  · exact use (pair3v100 ⟨i.val-100,by omega⟩ j) (by change 100+(i.val-100)=i.val;omega)
  by_cases h105:i.val<110
  · exact use (pair3v105 ⟨i.val-105,by omega⟩ j) (by change 105+(i.val-105)=i.val;omega)
  by_cases h110:i.val<115
  · exact use (pair3v110 ⟨i.val-110,by omega⟩ j) (by change 110+(i.val-110)=i.val;omega)
  exact use (pair3v115 ⟨i.val-115,by omega⟩ j) (by change 115+(i.val-115)=i.val;omega)
end Cached8101.Cross.Hall
