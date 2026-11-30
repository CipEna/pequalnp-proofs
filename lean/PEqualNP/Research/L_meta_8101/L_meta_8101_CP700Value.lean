import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairOrdering
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700TraceInput
namespace Cached8101.CP700Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,0,0⟩ : Shape)) (n : Nat) : Prop := match n with
  | 1 => edge J.toIndex 0 0
  | 2 => edge J.toIndex 0 1
  | 3 => edge J.toIndex 1 0
  | 4 => edge J.toIndex 1 1
  | 5 => edge J.toIndex 0 2
  | 6 => edge J.toIndex 1 2
  | 7 => edge J.toIndex 0 3
  | 8 => edge J.toIndex 1 3
  | 9 => edge J.toIndex 0 4
  | 10 => edge J.toIndex 1 4
  | 11 => edge J.toIndex 0 5
  | 12 => edge J.toIndex 1 5
  | 13 => edge J.toIndex 0 6
  | 14 => edge J.toIndex 1 6
  | 15 => edge J.toIndex 2 0
  | 16 => edge J.toIndex 2 1
  | 17 => edge J.toIndex 2 2
  | 18 => edge J.toIndex 2 3
  | 19 => edge J.toIndex 2 4
  | 20 => edge J.toIndex 2 5
  | 21 => edge J.toIndex 2 6
  | 22 => edge J.toIndex 3 0
  | 23 => edge J.toIndex 3 1
  | 24 => edge J.toIndex 3 2
  | 25 => edge J.toIndex 3 3
  | 26 => edge J.toIndex 3 4
  | 27 => edge J.toIndex 3 5
  | 28 => edge J.toIndex 3 6
  | 29 => edge J.toIndex 4 0
  | 30 => edge J.toIndex 4 1
  | 31 => edge J.toIndex 4 2
  | 32 => edge J.toIndex 4 3
  | 33 => edge J.toIndex 4 4
  | 34 => edge J.toIndex 4 5
  | 35 => edge J.toIndex 4 6
  | 36 => edge J.toIndex 5 0
  | 37 => edge J.toIndex 5 1
  | 38 => edge J.toIndex 5 2
  | 39 => edge J.toIndex 5 3
  | 40 => edge J.toIndex 5 4
  | 41 => edge J.toIndex 5 5
  | 42 => edge J.toIndex 5 6
  | 43 => edge J.toIndex 6 0
  | 44 => edge J.toIndex 6 1
  | 45 => edge J.toIndex 6 2
  | 46 => edge J.toIndex 6 3
  | 47 => edge J.toIndex 6 4
  | 48 => edge J.toIndex 6 5
  | 49 => edge J.toIndex 6 6
  | 50 => g J.toIndex false 0 1
  | 51 => J.r false 0 = 0
  | 52 => J.r false 0 = 1
  | 53 => J.r false 0 = 2
  | 54 => J.r false 0 = 3
  | 55 => J.r false 0 = 4
  | 56 => g J.toIndex false 0 0
  | 57 => g J.toIndex false 0 2
  | 58 => g J.toIndex false 0 3
  | 59 => g J.toIndex false 0 4
  | 60 => ph J.toIndex false 0 0
  | 61 => ph J.toIndex false 0 1
  | 62 => ph J.toIndex false 0 2
  | 63 => ph J.toIndex false 0 3
  | 64 => ph J.toIndex false 0 4
  | 65 => pure J.toIndex false 0
  | 66 => pure J.toIndex false 1
  | 67 => pure J.toIndex false 2
  | 68 => pure J.toIndex false 3
  | 69 => pure J.toIndex false 4
  | 70 => g J.toIndex true 0 0
  | 71 => g J.toIndex false 1 0
  | 72 => g J.toIndex false 2 0
  | 73 => g J.toIndex false 3 0
  | 74 => g J.toIndex false 4 0
  | 75 => g J.toIndex false 5 0
  | 76 => g J.toIndex false 6 0
  | 77 => g J.toIndex true 0 1
  | 78 => g J.toIndex false 1 1
  | 79 => g J.toIndex false 2 1
  | 80 => g J.toIndex false 3 1
  | 81 => g J.toIndex false 4 1
  | 82 => g J.toIndex false 5 1
  | 83 => g J.toIndex false 6 1
  | 84 => g J.toIndex true 0 2
  | 85 => g J.toIndex false 1 2
  | 86 => g J.toIndex false 2 2
  | 87 => g J.toIndex false 3 2
  | 88 => g J.toIndex false 4 2
  | 89 => g J.toIndex false 5 2
  | 90 => g J.toIndex false 6 2
  | 91 => g J.toIndex true 0 3
  | 92 => g J.toIndex false 1 3
  | 93 => g J.toIndex false 2 3
  | 94 => g J.toIndex false 3 3
  | 95 => g J.toIndex false 4 3
  | 96 => g J.toIndex false 5 3
  | 97 => g J.toIndex false 6 3
  | 98 => g J.toIndex true 0 4
  | 99 => g J.toIndex false 1 4
  | 100 => g J.toIndex false 2 4
  | 101 => g J.toIndex false 3 4
  | 102 => g J.toIndex false 4 4
  | 103 => g J.toIndex false 5 4
  | 104 => g J.toIndex false 6 4
  | 105 => omitAt J.toIndex false 0 1 0
  | 106 => g J.toIndex true 1 0
  | 107 => g J.toIndex true 2 0
  | 108 => g J.toIndex true 3 0
  | 109 => g J.toIndex true 4 0
  | 110 => g J.toIndex true 5 0
  | 111 => g J.toIndex true 6 0
  | 112 => omitAt J.toIndex false 0 1 1
  | 113 => g J.toIndex true 1 1
  | 114 => g J.toIndex true 2 1
  | 115 => g J.toIndex true 3 1
  | 116 => g J.toIndex true 4 1
  | 117 => g J.toIndex true 5 1
  | 118 => g J.toIndex true 6 1
  | 119 => omitAt J.toIndex false 0 1 2
  | 120 => g J.toIndex true 1 2
  | 121 => g J.toIndex true 2 2
  | 122 => g J.toIndex true 3 2
  | 123 => g J.toIndex true 4 2
  | 124 => g J.toIndex true 5 2
  | 125 => g J.toIndex true 6 2
  | 126 => omitAt J.toIndex false 0 1 3
  | 127 => g J.toIndex true 1 3
  | 128 => g J.toIndex true 2 3
  | 129 => g J.toIndex true 3 3
  | 130 => g J.toIndex true 4 3
  | 131 => g J.toIndex true 5 3
  | 132 => g J.toIndex true 6 3
  | 133 => omitAt J.toIndex false 0 1 4
  | 134 => g J.toIndex true 1 4
  | 135 => g J.toIndex true 2 4
  | 136 => g J.toIndex true 3 4
  | 137 => g J.toIndex true 4 4
  | 138 => g J.toIndex true 5 4
  | 139 => g J.toIndex true 6 4
  | 140 => omitAt J.toIndex false 0 2 0
  | 141 => omitAt J.toIndex false 0 2 1
  | 142 => omitAt J.toIndex false 0 2 2
  | 143 => omitAt J.toIndex false 0 2 3
  | 144 => omitAt J.toIndex false 0 2 4
  | 145 => omitAt J.toIndex false 0 3 0
  | 146 => omitAt J.toIndex false 0 3 1
  | 147 => omitAt J.toIndex false 0 3 2
  | 148 => omitAt J.toIndex false 0 3 3
  | 149 => omitAt J.toIndex false 0 3 4
  | 150 => omitAt J.toIndex false 0 4 0
  | 151 => omitAt J.toIndex false 0 4 1
  | 152 => omitAt J.toIndex false 0 4 2
  | 153 => omitAt J.toIndex false 0 4 3
  | 154 => omitAt J.toIndex false 0 4 4
  | 155 => omitAt J.toIndex false 0 5 0
  | 156 => omitAt J.toIndex false 0 5 1
  | 157 => omitAt J.toIndex false 0 5 2
  | 158 => omitAt J.toIndex false 0 5 3
  | 159 => omitAt J.toIndex false 0 5 4
  | 160 => omitAt J.toIndex false 0 6 0
  | 161 => omitAt J.toIndex false 0 6 1
  | 162 => omitAt J.toIndex false 0 6 2
  | 163 => omitAt J.toIndex false 0 6 3
  | 164 => omitAt J.toIndex false 0 6 4
  | 165 => J.r false 1 = 0
  | 166 => J.r false 1 = 1
  | 167 => J.r false 1 = 2
  | 168 => J.r false 1 = 3
  | 169 => J.r false 1 = 4
  | 170 => ph J.toIndex false 1 0
  | 171 => ph J.toIndex false 1 1
  | 172 => ph J.toIndex false 1 2
  | 173 => ph J.toIndex false 1 3
  | 174 => ph J.toIndex false 1 4
  | 175 => omitAt J.toIndex false 1 0 0
  | 176 => omitAt J.toIndex false 1 0 1
  | 177 => omitAt J.toIndex false 1 0 2
  | 178 => omitAt J.toIndex false 1 0 3
  | 179 => omitAt J.toIndex false 1 0 4
  | 180 => omitAt J.toIndex false 1 2 0
  | 181 => omitAt J.toIndex false 1 2 1
  | 182 => omitAt J.toIndex false 1 2 2
  | 183 => omitAt J.toIndex false 1 2 3
  | 184 => omitAt J.toIndex false 1 2 4
  | 185 => omitAt J.toIndex false 1 3 0
  | 186 => omitAt J.toIndex false 1 3 1
  | 187 => omitAt J.toIndex false 1 3 2
  | 188 => omitAt J.toIndex false 1 3 3
  | 189 => omitAt J.toIndex false 1 3 4
  | 190 => omitAt J.toIndex false 1 4 0
  | 191 => omitAt J.toIndex false 1 4 1
  | 192 => omitAt J.toIndex false 1 4 2
  | 193 => omitAt J.toIndex false 1 4 3
  | 194 => omitAt J.toIndex false 1 4 4
  | 195 => omitAt J.toIndex false 1 5 0
  | 196 => omitAt J.toIndex false 1 5 1
  | 197 => omitAt J.toIndex false 1 5 2
  | 198 => omitAt J.toIndex false 1 5 3
  | 199 => omitAt J.toIndex false 1 5 4
  | 200 => omitAt J.toIndex false 1 6 0
  | 201 => omitAt J.toIndex false 1 6 1
  | 202 => omitAt J.toIndex false 1 6 2
  | 203 => omitAt J.toIndex false 1 6 3
  | 204 => omitAt J.toIndex false 1 6 4
  | 205 => J.r false 2 = 0
  | 206 => J.r false 2 = 1
  | 207 => J.r false 2 = 2
  | 208 => J.r false 2 = 3
  | 209 => J.r false 2 = 4
  | 210 => ph J.toIndex false 2 0
  | 211 => ph J.toIndex false 2 1
  | 212 => ph J.toIndex false 2 2
  | 213 => ph J.toIndex false 2 3
  | 214 => ph J.toIndex false 2 4
  | 215 => omitAt J.toIndex false 2 0 0
  | 216 => omitAt J.toIndex false 2 0 1
  | 217 => omitAt J.toIndex false 2 0 2
  | 218 => omitAt J.toIndex false 2 0 3
  | 219 => omitAt J.toIndex false 2 0 4
  | 220 => omitAt J.toIndex false 2 1 0
  | 221 => omitAt J.toIndex false 2 1 1
  | 222 => omitAt J.toIndex false 2 1 2
  | 223 => omitAt J.toIndex false 2 1 3
  | 224 => omitAt J.toIndex false 2 1 4
  | 225 => omitAt J.toIndex false 2 3 0
  | 226 => omitAt J.toIndex false 2 3 1
  | 227 => omitAt J.toIndex false 2 3 2
  | 228 => omitAt J.toIndex false 2 3 3
  | 229 => omitAt J.toIndex false 2 3 4
  | 230 => omitAt J.toIndex false 2 4 0
  | 231 => omitAt J.toIndex false 2 4 1
  | 232 => omitAt J.toIndex false 2 4 2
  | 233 => omitAt J.toIndex false 2 4 3
  | 234 => omitAt J.toIndex false 2 4 4
  | 235 => omitAt J.toIndex false 2 5 0
  | 236 => omitAt J.toIndex false 2 5 1
  | 237 => omitAt J.toIndex false 2 5 2
  | 238 => omitAt J.toIndex false 2 5 3
  | 239 => omitAt J.toIndex false 2 5 4
  | 240 => omitAt J.toIndex false 2 6 0
  | 241 => omitAt J.toIndex false 2 6 1
  | 242 => omitAt J.toIndex false 2 6 2
  | 243 => omitAt J.toIndex false 2 6 3
  | 244 => omitAt J.toIndex false 2 6 4
  | 245 => J.r false 3 = 0
  | 246 => J.r false 3 = 1
  | 247 => J.r false 3 = 2
  | 248 => J.r false 3 = 3
  | 249 => J.r false 3 = 4
  | 250 => ph J.toIndex false 3 0
  | 251 => ph J.toIndex false 3 1
  | 252 => ph J.toIndex false 3 2
  | 253 => ph J.toIndex false 3 3
  | 254 => ph J.toIndex false 3 4
  | 255 => omitAt J.toIndex false 3 0 0
  | 256 => omitAt J.toIndex false 3 0 1
  | 257 => omitAt J.toIndex false 3 0 2
  | 258 => omitAt J.toIndex false 3 0 3
  | 259 => omitAt J.toIndex false 3 0 4
  | 260 => omitAt J.toIndex false 3 1 0
  | 261 => omitAt J.toIndex false 3 1 1
  | 262 => omitAt J.toIndex false 3 1 2
  | 263 => omitAt J.toIndex false 3 1 3
  | 264 => omitAt J.toIndex false 3 1 4
  | 265 => omitAt J.toIndex false 3 2 0
  | 266 => omitAt J.toIndex false 3 2 1
  | 267 => omitAt J.toIndex false 3 2 2
  | 268 => omitAt J.toIndex false 3 2 3
  | 269 => omitAt J.toIndex false 3 2 4
  | 270 => omitAt J.toIndex false 3 4 0
  | 271 => omitAt J.toIndex false 3 4 1
  | 272 => omitAt J.toIndex false 3 4 2
  | 273 => omitAt J.toIndex false 3 4 3
  | 274 => omitAt J.toIndex false 3 4 4
  | 275 => omitAt J.toIndex false 3 5 0
  | 276 => omitAt J.toIndex false 3 5 1
  | 277 => omitAt J.toIndex false 3 5 2
  | 278 => omitAt J.toIndex false 3 5 3
  | 279 => omitAt J.toIndex false 3 5 4
  | 280 => omitAt J.toIndex false 3 6 0
  | 281 => omitAt J.toIndex false 3 6 1
  | 282 => omitAt J.toIndex false 3 6 2
  | 283 => omitAt J.toIndex false 3 6 3
  | 284 => omitAt J.toIndex false 3 6 4
  | 285 => J.r false 4 = 0
  | 286 => J.r false 4 = 1
  | 287 => J.r false 4 = 2
  | 288 => J.r false 4 = 3
  | 289 => J.r false 4 = 4
  | 290 => ph J.toIndex false 4 0
  | 291 => ph J.toIndex false 4 1
  | 292 => ph J.toIndex false 4 2
  | 293 => ph J.toIndex false 4 3
  | 294 => ph J.toIndex false 4 4
  | 295 => omitAt J.toIndex false 4 0 0
  | 296 => omitAt J.toIndex false 4 0 1
  | 297 => omitAt J.toIndex false 4 0 2
  | 298 => omitAt J.toIndex false 4 0 3
  | 299 => omitAt J.toIndex false 4 0 4
  | 300 => omitAt J.toIndex false 4 1 0
  | 301 => omitAt J.toIndex false 4 1 1
  | 302 => omitAt J.toIndex false 4 1 2
  | 303 => omitAt J.toIndex false 4 1 3
  | 304 => omitAt J.toIndex false 4 1 4
  | 305 => omitAt J.toIndex false 4 2 0
  | 306 => omitAt J.toIndex false 4 2 1
  | 307 => omitAt J.toIndex false 4 2 2
  | 308 => omitAt J.toIndex false 4 2 3
  | 309 => omitAt J.toIndex false 4 2 4
  | 310 => omitAt J.toIndex false 4 3 0
  | 311 => omitAt J.toIndex false 4 3 1
  | 312 => omitAt J.toIndex false 4 3 2
  | 313 => omitAt J.toIndex false 4 3 3
  | 314 => omitAt J.toIndex false 4 3 4
  | 315 => omitAt J.toIndex false 4 5 0
  | 316 => omitAt J.toIndex false 4 5 1
  | 317 => omitAt J.toIndex false 4 5 2
  | 318 => omitAt J.toIndex false 4 5 3
  | 319 => omitAt J.toIndex false 4 5 4
  | 320 => omitAt J.toIndex false 4 6 0
  | 321 => omitAt J.toIndex false 4 6 1
  | 322 => omitAt J.toIndex false 4 6 2
  | 323 => omitAt J.toIndex false 4 6 3
  | 324 => omitAt J.toIndex false 4 6 4
  | 325 => J.r false 5 = 0
  | 326 => J.r false 5 = 1
  | 327 => J.r false 5 = 2
  | 328 => J.r false 5 = 3
  | 329 => J.r false 5 = 4
  | 330 => ph J.toIndex false 5 0
  | 331 => ph J.toIndex false 5 1
  | 332 => ph J.toIndex false 5 2
  | 333 => ph J.toIndex false 5 3
  | 334 => ph J.toIndex false 5 4
  | 335 => omitAt J.toIndex false 5 0 0
  | 336 => omitAt J.toIndex false 5 0 1
  | 337 => omitAt J.toIndex false 5 0 2
  | 338 => omitAt J.toIndex false 5 0 3
  | 339 => omitAt J.toIndex false 5 0 4
  | 340 => omitAt J.toIndex false 5 1 0
  | 341 => omitAt J.toIndex false 5 1 1
  | 342 => omitAt J.toIndex false 5 1 2
  | 343 => omitAt J.toIndex false 5 1 3
  | 344 => omitAt J.toIndex false 5 1 4
  | 345 => omitAt J.toIndex false 5 2 0
  | 346 => omitAt J.toIndex false 5 2 1
  | 347 => omitAt J.toIndex false 5 2 2
  | 348 => omitAt J.toIndex false 5 2 3
  | 349 => omitAt J.toIndex false 5 2 4
  | 350 => omitAt J.toIndex false 5 3 0
  | 351 => omitAt J.toIndex false 5 3 1
  | 352 => omitAt J.toIndex false 5 3 2
  | 353 => omitAt J.toIndex false 5 3 3
  | 354 => omitAt J.toIndex false 5 3 4
  | 355 => omitAt J.toIndex false 5 4 0
  | 356 => omitAt J.toIndex false 5 4 1
  | 357 => omitAt J.toIndex false 5 4 2
  | 358 => omitAt J.toIndex false 5 4 3
  | 359 => omitAt J.toIndex false 5 4 4
  | 360 => omitAt J.toIndex false 5 6 0
  | 361 => omitAt J.toIndex false 5 6 1
  | 362 => omitAt J.toIndex false 5 6 2
  | 363 => omitAt J.toIndex false 5 6 3
  | 364 => omitAt J.toIndex false 5 6 4
  | 365 => J.r false 6 = 0
  | 366 => J.r false 6 = 1
  | 367 => J.r false 6 = 2
  | 368 => J.r false 6 = 3
  | 369 => J.r false 6 = 4
  | 370 => ph J.toIndex false 6 0
  | 371 => ph J.toIndex false 6 1
  | 372 => ph J.toIndex false 6 2
  | 373 => ph J.toIndex false 6 3
  | 374 => ph J.toIndex false 6 4
  | 375 => omitAt J.toIndex false 6 0 0
  | 376 => omitAt J.toIndex false 6 0 1
  | 377 => omitAt J.toIndex false 6 0 2
  | 378 => omitAt J.toIndex false 6 0 3
  | 379 => omitAt J.toIndex false 6 0 4
  | 380 => omitAt J.toIndex false 6 1 0
  | 381 => omitAt J.toIndex false 6 1 1
  | 382 => omitAt J.toIndex false 6 1 2
  | 383 => omitAt J.toIndex false 6 1 3
  | 384 => omitAt J.toIndex false 6 1 4
  | 385 => omitAt J.toIndex false 6 2 0
  | 386 => omitAt J.toIndex false 6 2 1
  | 387 => omitAt J.toIndex false 6 2 2
  | 388 => omitAt J.toIndex false 6 2 3
  | 389 => omitAt J.toIndex false 6 2 4
  | 390 => omitAt J.toIndex false 6 3 0
  | 391 => omitAt J.toIndex false 6 3 1
  | 392 => omitAt J.toIndex false 6 3 2
  | 393 => omitAt J.toIndex false 6 3 3
  | 394 => omitAt J.toIndex false 6 3 4
  | 395 => omitAt J.toIndex false 6 4 0
  | 396 => omitAt J.toIndex false 6 4 1
  | 397 => omitAt J.toIndex false 6 4 2
  | 398 => omitAt J.toIndex false 6 4 3
  | 399 => omitAt J.toIndex false 6 4 4
  | 400 => omitAt J.toIndex false 6 5 0
  | 401 => omitAt J.toIndex false 6 5 1
  | 402 => omitAt J.toIndex false 6 5 2
  | 403 => omitAt J.toIndex false 6 5 3
  | 404 => omitAt J.toIndex false 6 5 4
  | 405 => J.r true 0 = 0
  | 406 => J.r true 0 = 1
  | 407 => J.r true 0 = 2
  | 408 => J.r true 0 = 3
  | 409 => J.r true 0 = 4
  | 410 => ph J.toIndex true 0 0
  | 411 => ph J.toIndex true 0 1
  | 412 => ph J.toIndex true 0 2
  | 413 => ph J.toIndex true 0 3
  | 414 => ph J.toIndex true 0 4
  | 415 => pure J.toIndex true 0
  | 416 => pure J.toIndex true 1
  | 417 => pure J.toIndex true 2
  | 418 => pure J.toIndex true 3
  | 419 => pure J.toIndex true 4
  | 420 => omitAt J.toIndex true 0 1 0
  | 421 => omitAt J.toIndex true 0 1 1
  | 422 => omitAt J.toIndex true 0 1 2
  | 423 => omitAt J.toIndex true 0 1 3
  | 424 => omitAt J.toIndex true 0 1 4
  | 425 => omitAt J.toIndex true 0 2 0
  | 426 => omitAt J.toIndex true 0 2 1
  | 427 => omitAt J.toIndex true 0 2 2
  | 428 => omitAt J.toIndex true 0 2 3
  | 429 => omitAt J.toIndex true 0 2 4
  | 430 => omitAt J.toIndex true 0 3 0
  | 431 => omitAt J.toIndex true 0 3 1
  | 432 => omitAt J.toIndex true 0 3 2
  | 433 => omitAt J.toIndex true 0 3 3
  | 434 => omitAt J.toIndex true 0 3 4
  | 435 => omitAt J.toIndex true 0 4 0
  | 436 => omitAt J.toIndex true 0 4 1
  | 437 => omitAt J.toIndex true 0 4 2
  | 438 => omitAt J.toIndex true 0 4 3
  | 439 => omitAt J.toIndex true 0 4 4
  | 440 => omitAt J.toIndex true 0 5 0
  | 441 => omitAt J.toIndex true 0 5 1
  | 442 => omitAt J.toIndex true 0 5 2
  | 443 => omitAt J.toIndex true 0 5 3
  | 444 => omitAt J.toIndex true 0 5 4
  | 445 => omitAt J.toIndex true 0 6 0
  | 446 => omitAt J.toIndex true 0 6 1
  | 447 => omitAt J.toIndex true 0 6 2
  | 448 => omitAt J.toIndex true 0 6 3
  | 449 => omitAt J.toIndex true 0 6 4
  | 450 => J.r true 1 = 0
  | 451 => J.r true 1 = 1
  | 452 => J.r true 1 = 2
  | 453 => J.r true 1 = 3
  | 454 => J.r true 1 = 4
  | 455 => ph J.toIndex true 1 0
  | 456 => ph J.toIndex true 1 1
  | 457 => ph J.toIndex true 1 2
  | 458 => ph J.toIndex true 1 3
  | 459 => ph J.toIndex true 1 4
  | 460 => omitAt J.toIndex true 1 0 0
  | 461 => omitAt J.toIndex true 1 0 1
  | 462 => omitAt J.toIndex true 1 0 2
  | 463 => omitAt J.toIndex true 1 0 3
  | 464 => omitAt J.toIndex true 1 0 4
  | 465 => omitAt J.toIndex true 1 2 0
  | 466 => omitAt J.toIndex true 1 2 1
  | 467 => omitAt J.toIndex true 1 2 2
  | 468 => omitAt J.toIndex true 1 2 3
  | 469 => omitAt J.toIndex true 1 2 4
  | 470 => omitAt J.toIndex true 1 3 0
  | 471 => omitAt J.toIndex true 1 3 1
  | 472 => omitAt J.toIndex true 1 3 2
  | 473 => omitAt J.toIndex true 1 3 3
  | 474 => omitAt J.toIndex true 1 3 4
  | 475 => omitAt J.toIndex true 1 4 0
  | 476 => omitAt J.toIndex true 1 4 1
  | 477 => omitAt J.toIndex true 1 4 2
  | 478 => omitAt J.toIndex true 1 4 3
  | 479 => omitAt J.toIndex true 1 4 4
  | 480 => omitAt J.toIndex true 1 5 0
  | 481 => omitAt J.toIndex true 1 5 1
  | 482 => omitAt J.toIndex true 1 5 2
  | 483 => omitAt J.toIndex true 1 5 3
  | 484 => omitAt J.toIndex true 1 5 4
  | 485 => omitAt J.toIndex true 1 6 0
  | 486 => omitAt J.toIndex true 1 6 1
  | 487 => omitAt J.toIndex true 1 6 2
  | 488 => omitAt J.toIndex true 1 6 3
  | 489 => omitAt J.toIndex true 1 6 4
  | 490 => J.r true 2 = 0
  | 491 => J.r true 2 = 1
  | 492 => J.r true 2 = 2
  | 493 => J.r true 2 = 3
  | 494 => J.r true 2 = 4
  | 495 => ph J.toIndex true 2 0
  | 496 => ph J.toIndex true 2 1
  | 497 => ph J.toIndex true 2 2
  | 498 => ph J.toIndex true 2 3
  | 499 => ph J.toIndex true 2 4
  | 500 => omitAt J.toIndex true 2 0 0
  | 501 => omitAt J.toIndex true 2 0 1
  | 502 => omitAt J.toIndex true 2 0 2
  | 503 => omitAt J.toIndex true 2 0 3
  | 504 => omitAt J.toIndex true 2 0 4
  | 505 => omitAt J.toIndex true 2 1 0
  | 506 => omitAt J.toIndex true 2 1 1
  | 507 => omitAt J.toIndex true 2 1 2
  | 508 => omitAt J.toIndex true 2 1 3
  | 509 => omitAt J.toIndex true 2 1 4
  | 510 => omitAt J.toIndex true 2 3 0
  | 511 => omitAt J.toIndex true 2 3 1
  | 512 => omitAt J.toIndex true 2 3 2
  | 513 => omitAt J.toIndex true 2 3 3
  | 514 => omitAt J.toIndex true 2 3 4
  | 515 => omitAt J.toIndex true 2 4 0
  | 516 => omitAt J.toIndex true 2 4 1
  | 517 => omitAt J.toIndex true 2 4 2
  | 518 => omitAt J.toIndex true 2 4 3
  | 519 => omitAt J.toIndex true 2 4 4
  | 520 => omitAt J.toIndex true 2 5 0
  | 521 => omitAt J.toIndex true 2 5 1
  | 522 => omitAt J.toIndex true 2 5 2
  | 523 => omitAt J.toIndex true 2 5 3
  | 524 => omitAt J.toIndex true 2 5 4
  | 525 => omitAt J.toIndex true 2 6 0
  | 526 => omitAt J.toIndex true 2 6 1
  | 527 => omitAt J.toIndex true 2 6 2
  | 528 => omitAt J.toIndex true 2 6 3
  | 529 => omitAt J.toIndex true 2 6 4
  | 530 => J.r true 3 = 0
  | 531 => J.r true 3 = 1
  | 532 => J.r true 3 = 2
  | 533 => J.r true 3 = 3
  | 534 => J.r true 3 = 4
  | 535 => ph J.toIndex true 3 0
  | 536 => ph J.toIndex true 3 1
  | 537 => ph J.toIndex true 3 2
  | 538 => ph J.toIndex true 3 3
  | 539 => ph J.toIndex true 3 4
  | 540 => omitAt J.toIndex true 3 0 0
  | 541 => omitAt J.toIndex true 3 0 1
  | 542 => omitAt J.toIndex true 3 0 2
  | 543 => omitAt J.toIndex true 3 0 3
  | 544 => omitAt J.toIndex true 3 0 4
  | 545 => omitAt J.toIndex true 3 1 0
  | 546 => omitAt J.toIndex true 3 1 1
  | 547 => omitAt J.toIndex true 3 1 2
  | 548 => omitAt J.toIndex true 3 1 3
  | 549 => omitAt J.toIndex true 3 1 4
  | 550 => omitAt J.toIndex true 3 2 0
  | 551 => omitAt J.toIndex true 3 2 1
  | 552 => omitAt J.toIndex true 3 2 2
  | 553 => omitAt J.toIndex true 3 2 3
  | 554 => omitAt J.toIndex true 3 2 4
  | 555 => omitAt J.toIndex true 3 4 0
  | 556 => omitAt J.toIndex true 3 4 1
  | 557 => omitAt J.toIndex true 3 4 2
  | 558 => omitAt J.toIndex true 3 4 3
  | 559 => omitAt J.toIndex true 3 4 4
  | 560 => omitAt J.toIndex true 3 5 0
  | 561 => omitAt J.toIndex true 3 5 1
  | 562 => omitAt J.toIndex true 3 5 2
  | 563 => omitAt J.toIndex true 3 5 3
  | 564 => omitAt J.toIndex true 3 5 4
  | 565 => omitAt J.toIndex true 3 6 0
  | 566 => omitAt J.toIndex true 3 6 1
  | 567 => omitAt J.toIndex true 3 6 2
  | 568 => omitAt J.toIndex true 3 6 3
  | 569 => omitAt J.toIndex true 3 6 4
  | 570 => J.r true 4 = 0
  | 571 => J.r true 4 = 1
  | 572 => J.r true 4 = 2
  | 573 => J.r true 4 = 3
  | 574 => J.r true 4 = 4
  | 575 => ph J.toIndex true 4 0
  | 576 => ph J.toIndex true 4 1
  | 577 => ph J.toIndex true 4 2
  | 578 => ph J.toIndex true 4 3
  | 579 => ph J.toIndex true 4 4
  | 580 => omitAt J.toIndex true 4 0 0
  | 581 => omitAt J.toIndex true 4 0 1
  | 582 => omitAt J.toIndex true 4 0 2
  | 583 => omitAt J.toIndex true 4 0 3
  | 584 => omitAt J.toIndex true 4 0 4
  | 585 => omitAt J.toIndex true 4 1 0
  | 586 => omitAt J.toIndex true 4 1 1
  | 587 => omitAt J.toIndex true 4 1 2
  | 588 => omitAt J.toIndex true 4 1 3
  | 589 => omitAt J.toIndex true 4 1 4
  | 590 => omitAt J.toIndex true 4 2 0
  | 591 => omitAt J.toIndex true 4 2 1
  | 592 => omitAt J.toIndex true 4 2 2
  | 593 => omitAt J.toIndex true 4 2 3
  | 594 => omitAt J.toIndex true 4 2 4
  | 595 => omitAt J.toIndex true 4 3 0
  | 596 => omitAt J.toIndex true 4 3 1
  | 597 => omitAt J.toIndex true 4 3 2
  | 598 => omitAt J.toIndex true 4 3 3
  | 599 => omitAt J.toIndex true 4 3 4
  | 600 => omitAt J.toIndex true 4 5 0
  | 601 => omitAt J.toIndex true 4 5 1
  | 602 => omitAt J.toIndex true 4 5 2
  | 603 => omitAt J.toIndex true 4 5 3
  | 604 => omitAt J.toIndex true 4 5 4
  | 605 => omitAt J.toIndex true 4 6 0
  | 606 => omitAt J.toIndex true 4 6 1
  | 607 => omitAt J.toIndex true 4 6 2
  | 608 => omitAt J.toIndex true 4 6 3
  | 609 => omitAt J.toIndex true 4 6 4
  | 610 => J.r true 5 = 0
  | 611 => J.r true 5 = 1
  | 612 => J.r true 5 = 2
  | 613 => J.r true 5 = 3
  | 614 => J.r true 5 = 4
  | 615 => ph J.toIndex true 5 0
  | 616 => ph J.toIndex true 5 1
  | 617 => ph J.toIndex true 5 2
  | 618 => ph J.toIndex true 5 3
  | 619 => ph J.toIndex true 5 4
  | 620 => omitAt J.toIndex true 5 0 0
  | 621 => omitAt J.toIndex true 5 0 1
  | 622 => omitAt J.toIndex true 5 0 2
  | 623 => omitAt J.toIndex true 5 0 3
  | 624 => omitAt J.toIndex true 5 0 4
  | 625 => omitAt J.toIndex true 5 1 0
  | 626 => omitAt J.toIndex true 5 1 1
  | 627 => omitAt J.toIndex true 5 1 2
  | 628 => omitAt J.toIndex true 5 1 3
  | 629 => omitAt J.toIndex true 5 1 4
  | 630 => omitAt J.toIndex true 5 2 0
  | 631 => omitAt J.toIndex true 5 2 1
  | 632 => omitAt J.toIndex true 5 2 2
  | 633 => omitAt J.toIndex true 5 2 3
  | 634 => omitAt J.toIndex true 5 2 4
  | 635 => omitAt J.toIndex true 5 3 0
  | 636 => omitAt J.toIndex true 5 3 1
  | 637 => omitAt J.toIndex true 5 3 2
  | 638 => omitAt J.toIndex true 5 3 3
  | 639 => omitAt J.toIndex true 5 3 4
  | 640 => omitAt J.toIndex true 5 4 0
  | 641 => omitAt J.toIndex true 5 4 1
  | 642 => omitAt J.toIndex true 5 4 2
  | 643 => omitAt J.toIndex true 5 4 3
  | 644 => omitAt J.toIndex true 5 4 4
  | 645 => omitAt J.toIndex true 5 6 0
  | 646 => omitAt J.toIndex true 5 6 1
  | 647 => omitAt J.toIndex true 5 6 2
  | 648 => omitAt J.toIndex true 5 6 3
  | 649 => omitAt J.toIndex true 5 6 4
  | 650 => J.r true 6 = 0
  | 651 => J.r true 6 = 1
  | 652 => J.r true 6 = 2
  | 653 => J.r true 6 = 3
  | 654 => J.r true 6 = 4
  | 655 => ph J.toIndex true 6 0
  | 656 => ph J.toIndex true 6 1
  | 657 => ph J.toIndex true 6 2
  | 658 => ph J.toIndex true 6 3
  | 659 => ph J.toIndex true 6 4
  | 660 => omitAt J.toIndex true 6 0 0
  | 661 => omitAt J.toIndex true 6 0 1
  | 662 => omitAt J.toIndex true 6 0 2
  | 663 => omitAt J.toIndex true 6 0 3
  | 664 => omitAt J.toIndex true 6 0 4
  | 665 => omitAt J.toIndex true 6 1 0
  | 666 => omitAt J.toIndex true 6 1 1
  | 667 => omitAt J.toIndex true 6 1 2
  | 668 => omitAt J.toIndex true 6 1 3
  | 669 => omitAt J.toIndex true 6 1 4
  | 670 => omitAt J.toIndex true 6 2 0
  | 671 => omitAt J.toIndex true 6 2 1
  | 672 => omitAt J.toIndex true 6 2 2
  | 673 => omitAt J.toIndex true 6 2 3
  | 674 => omitAt J.toIndex true 6 2 4
  | 675 => omitAt J.toIndex true 6 3 0
  | 676 => omitAt J.toIndex true 6 3 1
  | 677 => omitAt J.toIndex true 6 3 2
  | 678 => omitAt J.toIndex true 6 3 3
  | 679 => omitAt J.toIndex true 6 3 4
  | 680 => omitAt J.toIndex true 6 4 0
  | 681 => omitAt J.toIndex true 6 4 1
  | 682 => omitAt J.toIndex true 6 4 2
  | 683 => omitAt J.toIndex true 6 4 3
  | 684 => omitAt J.toIndex true 6 4 4
  | 685 => omitAt J.toIndex true 6 5 0
  | 686 => omitAt J.toIndex true 6 5 1
  | 687 => omitAt J.toIndex true 6 5 2
  | 688 => omitAt J.toIndex true 6 5 3
  | 689 => omitAt J.toIndex true 6 5 4
  | _ => False
theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutN {P0 : Prop} (bad : P0 → False) : ¬ P0 := by
  classical
  exact if a0 : P0 then (False.elim (bad a0)) else (let z := a0; z)

theorem cutNP {P0 P1 : Prop} (bad : P0 → ¬ P1 → False) : ¬ P0 ∨ P1 := by
  classical
  exact if a0 : P0 then (if a1 : ¬ P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr (Classical.byContradiction (fun n => z n))))) else (let z := a0; (Or.inl z))

theorem cutNN {P0 P1 : Prop} (bad : P0 → P1 → False) : ¬ P0 ∨ ¬ P1 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (False.elim (bad a0 a1)) else (let z := a1; (Or.inr z))) else (let z := a0; (Or.inl z))

theorem cutNNP {P0 P1 P2 : Prop} (bad : P0 → P1 → ¬ P2 → False) : ¬ P0 ∨ ¬ P1 ∨ P2 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : ¬ P2 then (False.elim (bad a0 a1 a2)) else (let z := a2; (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))

theorem cutNNNN {P0 P1 P2 P3 : Prop} (bad : P0 → P1 → P2 → P3 → False) : ¬ P0 ∨ ¬ P1 ∨ ¬ P2 ∨ ¬ P3 := by
  classical
  exact if a0 : P0 then (if a1 : P1 then (if a2 : P2 then (if a3 : P3 then (False.elim (bad a0 a1 a2 a3)) else (let z := a3; (Or.inr (Or.inr (Or.inr z))))) else (let z := a2; (Or.inr (Or.inr (Or.inl z))))) else (let z := a1; (Or.inr (Or.inl z)))) else (let z := a0; (Or.inl z))
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,0,0⟩ : Shape)) (d p r) (hp : p < (⟨7,0,0⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨7,0,0⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 5 ∨ (5 ≤ r ∧ r < 5) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨7,0,0⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 5 ∨ (5 ≤ r ∧ r < 5) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 5, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.CP700Trace
