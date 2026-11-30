import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Value
namespace Cached8101.OS8Trace
open Restricted Restricted.EightCuts
set_option maxRecDepth 8000
theorem rules9 {c} {m : EightWindow c} (I : EightIndex m) : Input9 (value I) := by
  classical
  exact {
    c1191 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 2 2 (by decide) h0 h1))
    c1192 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 2 3 (by decide) h0 h1))
    c1197 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1199 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1201 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1203 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1205 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1206 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1207 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1209 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1210 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1211 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1212 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1213 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1214 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1215 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1216 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1219 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1220 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1221 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1223 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1224 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 2 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1226 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 4 1 (by decide) h0 h1))
    c1227 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 4 2 (by decide) h0 h1))
    c1228 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 4 3 (by decide) h0 h1))
    c1235 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1237 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1239 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1240 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 4 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1241 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1242 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1243 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1245 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1246 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1247 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1248 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 4 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1249 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1250 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1251 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 4 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1254 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1255 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1256 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1257 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1258 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1259 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1260 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 4 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1262 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 5 1 (by decide) h0 h1))
    c1263 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 5 2 (by decide) h0 h1))
    c1264 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 5 3 (by decide) h0 h1))
    c1269 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1270 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1271 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1273 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1275 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1278 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1279 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1280 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1281 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1282 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1283 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1284 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1285 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1286 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1287 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1288 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 5 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1291 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1292 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 5 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1293 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1294 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 5 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1295 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1296 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 5 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1298 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 6 1 (by decide) h0 h1))
    c1299 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 6 2 (by decide) h0 h1))
    c1300 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 6 3 (by decide) h0 h1))
    c1305 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1309 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1311 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1314 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1315 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1317 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
  }
theorem rules10 {c} {m : EightWindow c} (I : EightIndex m) : Input10 (value I) := by
  classical
  exact {
    c1318 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1319 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1320 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 6 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1321 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1322 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1323 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1324 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 6 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1327 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 6 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1329 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1330 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 6 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1331 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1332 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 6 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1334 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 7 1 (by decide) h0 h1))
    c1335 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 7 2 (by decide) h0 h1))
    c1336 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 3 7 3 (by decide) h0 h1))
    c1342 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1343 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1345 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1347 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1350 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1351 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1353 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1354 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1355 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1357 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1358 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 3 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1359 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 3 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1360 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 3 7 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1363 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 7 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1365 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1366 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 7 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1367 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1368 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 3 7 3 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1369 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ back I 4 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 4) ((I.pair 4 _).mpr (.inl rfl))))
    c1370 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,2} 4 (collect3 0 1 2 h0 h1 h2))) (by decide))
    c1371 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,1,3} 4 (collect3 0 1 3 h0 h1 h2))) (by decide))
    c1372 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {0,2,3} 4 (collect3 0 2 3 h0 h1 h2))) (by decide))
    c1373 := cutNNN (fun h0 h1 h2 => (Nat.not_lt_of_le (twoBack I {1,2,3} 4 (collect3 1 2 3 h0 h1 h2))) (by decide))
    c1374 := cutPPPP (fun h0 h1 h2 h3 => (by
           have e : ∀ w : Fin 4, ¬ route I 4 w := by intro w; fin_cases w <;> assumption
           exact e (I.r 4) rfl))
    c1375 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 1) (h0.symm.trans h1))
    c1376 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c1377 := cutNN (fun h0 h1 => (by decide : (0 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1378 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 2) (h0.symm.trans h1))
    c1379 := cutNN (fun h0 h1 => (by decide : (1 : Fin 4) ≠ 3) (h0.symm.trans h1))
    c1381 := cutNP (fun h0 h1 => h1 ((I.pair 4 0).mpr (.inl h0.symm)))
    c1382 := cutNP (fun h0 h1 => h1 ((I.pair 4 1).mpr (.inl h0.symm)))
    c1383 := cutNP (fun h0 h1 => h1 ((I.pair 4 2).mpr (.inl h0.symm)))
    c1384 := cutNP (fun h0 h1 => h1 ((I.pair 4 3).mpr (.inl h0.symm)))
    c1385 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,4} (v := m.target (I.x 4)) (collect5 0 1 2 3 4 h0 h1 h2 h3 h4))) (by decide))
    c1386 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,5} (v := m.target (I.x 4)) (collect5 0 1 2 3 5 h0 h1 h2 h3 h4))) (by decide))
    c1387 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,6} (v := m.target (I.x 4)) (collect5 0 1 2 3 6 h0 h1 h2 h3 h4))) (by decide))
    c1388 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,3,7} (v := m.target (I.x 4)) (collect5 0 1 2 3 7 h0 h1 h2 h3 h4))) (by decide))
    c1389 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,5} (v := m.target (I.x 4)) (collect5 0 1 2 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1390 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,6} (v := m.target (I.x 4)) (collect5 0 1 2 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1391 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,4,7} (v := m.target (I.x 4)) (collect5 0 1 2 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1392 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,6} (v := m.target (I.x 4)) (collect5 0 1 2 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1393 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,5,7} (v := m.target (I.x 4)) (collect5 0 1 2 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1394 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,2,6,7} (v := m.target (I.x 4)) (collect5 0 1 2 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1395 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,5} (v := m.target (I.x 4)) (collect5 0 1 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1396 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,6} (v := m.target (I.x 4)) (collect5 0 1 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1397 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,4,7} (v := m.target (I.x 4)) (collect5 0 1 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1398 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,5,6} (v := m.target (I.x 4)) (collect5 0 1 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1399 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,5,7} (v := m.target (I.x 4)) (collect5 0 1 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1400 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,3,6,7} (v := m.target (I.x 4)) (collect5 0 1 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1401 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,6} (v := m.target (I.x 4)) (collect5 0 1 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1402 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,5,7} (v := m.target (I.x 4)) (collect5 0 1 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1403 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,4,6,7} (v := m.target (I.x 4)) (collect5 0 1 4 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1404 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,1,5,6,7} (v := m.target (I.x 4)) (collect5 0 1 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1405 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,5} (v := m.target (I.x 4)) (collect5 0 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1407 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,4,7} (v := m.target (I.x 4)) (collect5 0 2 3 4 7 h0 h1 h2 h3 h4))) (by decide))
    c1408 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,6} (v := m.target (I.x 4)) (collect5 0 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1409 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,5,7} (v := m.target (I.x 4)) (collect5 0 2 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1410 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,3,6,7} (v := m.target (I.x 4)) (collect5 0 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1411 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,6} (v := m.target (I.x 4)) (collect5 0 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1412 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,4,5,7} (v := m.target (I.x 4)) (collect5 0 2 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1414 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,2,5,6,7} (v := m.target (I.x 4)) (collect5 0 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1415 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,6} (v := m.target (I.x 4)) (collect5 0 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1416 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,4,5,7} (v := m.target (I.x 4)) (collect5 0 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1418 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,3,5,6,7} (v := m.target (I.x 4)) (collect5 0 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1419 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {0,4,5,6,7} (v := m.target (I.x 4)) (collect5 0 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
  }
theorem rules11 {c} {m : EightWindow c} (I : EightIndex m) : Input11 (value I) := by
  classical
  exact {
    c1420 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,5} (v := m.target (I.x 4)) (collect5 1 2 3 4 5 h0 h1 h2 h3 h4))) (by decide))
    c1421 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,4,6} (v := m.target (I.x 4)) (collect5 1 2 3 4 6 h0 h1 h2 h3 h4))) (by decide))
    c1423 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,5,6} (v := m.target (I.x 4)) (collect5 1 2 3 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1424 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,5,7} (v := m.target (I.x 4)) (collect5 1 2 3 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1425 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,3,6,7} (v := m.target (I.x 4)) (collect5 1 2 3 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1426 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,6} (v := m.target (I.x 4)) (collect5 1 2 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1427 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,4,5,7} (v := m.target (I.x 4)) (collect5 1 2 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1429 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,2,5,6,7} (v := m.target (I.x 4)) (collect5 1 2 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1430 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,5,6} (v := m.target (I.x 4)) (collect5 1 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1431 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,4,5,7} (v := m.target (I.x 4)) (collect5 1 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1433 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,3,5,6,7} (v := m.target (I.x 4)) (collect5 1 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1434 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {1,4,5,6,7} (v := m.target (I.x 4)) (collect5 1 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1435 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,6} (v := m.target (I.x 4)) (collect5 2 3 4 5 6 h0 h1 h2 h3 h4))) (by decide))
    c1436 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,4,5,7} (v := m.target (I.x 4)) (collect5 2 3 4 5 7 h0 h1 h2 h3 h4))) (by decide))
    c1438 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,3,5,6,7} (v := m.target (I.x 4)) (collect5 2 3 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1439 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {2,4,5,6,7} (v := m.target (I.x 4)) (collect5 2 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1440 := cutNNNNN (fun h0 h1 h2 h3 h4 => (Nat.not_lt_of_le (fourThrough I {3,4,5,6,7} (v := m.target (I.x 4)) (collect5 3 4 5 6 7 h0 h1 h2 h3 h4))) (by decide))
    c1441 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 4 0 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1442 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 4 1 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1443 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 4 2 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1444 := cutPPPP (fun h0 h1 h2 h3 => h0 (thinOfOnly I 4 3 (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim)))
    c1445 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 0 0 (by decide) h0 h1))
    c1446 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 0 1 (by decide) h0 h1))
    c1452 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 0 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1455 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 0 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1463 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 0 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1474 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 0 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1476 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 0 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1477 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 0 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1481 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 1 0 (by decide) h0 h1))
    c1482 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 1 1 (by decide) h0 h1))
    c1483 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 1 2 (by decide) h0 h1))
    c1485 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1486 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1487 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1488 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1489 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1490 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1491 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1493 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1494 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1497 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1498 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1499 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1500 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1501 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1502 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1505 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1506 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 1 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1509 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 1 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1510 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 1 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1511 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1512 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 1 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1513 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1514 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 1 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1517 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 2 0 (by decide) h0 h1))
    c1518 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 2 1 (by decide) h0 h1))
    c1519 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 2 2 (by decide) h0 h1))
    c1520 := cutNNP (fun h0 h1 h2 => h2 (localEdge I 4 2 3 (by decide) h0 h1))
    c1521 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1522 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1523 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 1 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1525 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1526 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1528 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1529 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1530 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 0 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1533 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1534 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1535 := cutNNPNP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => h4 z.1))
    c1536 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 2 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1537 := cutNNPPP (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => h4 z.1))
    c1538 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1540 := cutNNPNN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 1 3 (by decide) (by decide) h0 h1 h2).elim (fun z => z.2 h3) (fun z => z.2 h4))
    c1542 := cutNNPPN (fun h0 h1 h2 h3 h4 => (omitted I 4 2 2 3 (by decide) (by decide) h0 h1 h2).elim (fun z => h3 z.1) (fun z => z.2 h4))
    c1545 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 2 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1546 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 2 0 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1547 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
    c1548 := cutPPPPN (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 2 1 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact z.2 h4))
    c1549 := cutPPPPP (fun h0 h1 h2 h3 h4 => (by
           have z := omittedOne I 4 2 2 (by decide) (fun j ne => by fin_cases j <;> first | assumption | exact (ne rfl).elim) h3
           exact h4 z.1))
  }

end Cached8101.OS8Trace
