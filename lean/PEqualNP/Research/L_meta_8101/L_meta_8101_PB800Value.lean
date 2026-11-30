import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairEightPurity
import PEqualNP.Research.L_meta_8101.L_meta_8101_PB800TraceInput
namespace Cached8101.PB800Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (n : Nat) : Prop := match n with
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
  | 15 => edge J.toIndex 0 7
  | 16 => edge J.toIndex 1 7
  | 17 => edge J.toIndex 2 0
  | 18 => edge J.toIndex 2 1
  | 19 => edge J.toIndex 2 2
  | 20 => edge J.toIndex 2 3
  | 21 => edge J.toIndex 2 4
  | 22 => edge J.toIndex 2 5
  | 23 => edge J.toIndex 2 6
  | 24 => edge J.toIndex 2 7
  | 25 => edge J.toIndex 3 0
  | 26 => edge J.toIndex 3 1
  | 27 => edge J.toIndex 3 2
  | 28 => edge J.toIndex 3 3
  | 29 => edge J.toIndex 3 4
  | 30 => edge J.toIndex 3 5
  | 31 => edge J.toIndex 3 6
  | 32 => edge J.toIndex 3 7
  | 33 => edge J.toIndex 4 0
  | 34 => edge J.toIndex 4 1
  | 35 => edge J.toIndex 4 2
  | 36 => edge J.toIndex 4 3
  | 37 => edge J.toIndex 4 4
  | 38 => edge J.toIndex 4 5
  | 39 => edge J.toIndex 4 6
  | 40 => edge J.toIndex 4 7
  | 41 => edge J.toIndex 5 0
  | 42 => edge J.toIndex 5 1
  | 43 => edge J.toIndex 5 2
  | 44 => edge J.toIndex 5 3
  | 45 => edge J.toIndex 5 4
  | 46 => edge J.toIndex 5 5
  | 47 => edge J.toIndex 5 6
  | 48 => edge J.toIndex 5 7
  | 49 => edge J.toIndex 6 0
  | 50 => edge J.toIndex 6 1
  | 51 => edge J.toIndex 6 2
  | 52 => edge J.toIndex 6 3
  | 53 => edge J.toIndex 6 4
  | 54 => edge J.toIndex 6 5
  | 55 => edge J.toIndex 6 6
  | 56 => edge J.toIndex 6 7
  | 57 => edge J.toIndex 7 0
  | 58 => edge J.toIndex 7 1
  | 59 => edge J.toIndex 7 2
  | 60 => edge J.toIndex 7 3
  | 61 => edge J.toIndex 7 4
  | 62 => edge J.toIndex 7 5
  | 63 => edge J.toIndex 7 6
  | 64 => edge J.toIndex 7 7
  | 65 => g J.toIndex false 0 1
  | 66 => J.r false 0 = 0
  | 67 => J.r false 0 = 1
  | 68 => J.r false 0 = 2
  | 69 => J.r false 0 = 3
  | 70 => J.r false 0 = 4
  | 71 => J.r false 0 = 5
  | 72 => g J.toIndex false 0 0
  | 73 => g J.toIndex false 0 2
  | 74 => g J.toIndex false 0 3
  | 75 => g J.toIndex false 0 4
  | 76 => g J.toIndex false 0 5
  | 77 => ph J.toIndex false 0 0
  | 78 => ph J.toIndex false 0 1
  | 79 => ph J.toIndex false 0 2
  | 80 => ph J.toIndex false 0 3
  | 81 => ph J.toIndex false 0 4
  | 82 => ph J.toIndex false 0 5
  | 83 => pure J.toIndex false 0
  | 84 => pure J.toIndex false 1
  | 85 => pure J.toIndex false 2
  | 86 => pure J.toIndex false 3
  | 87 => pure J.toIndex false 4
  | 88 => pure J.toIndex false 5
  | 89 => g J.toIndex true 0 0
  | 90 => g J.toIndex false 1 0
  | 91 => g J.toIndex false 2 0
  | 92 => g J.toIndex false 3 0
  | 93 => g J.toIndex false 4 0
  | 94 => g J.toIndex false 5 0
  | 95 => g J.toIndex false 6 0
  | 96 => g J.toIndex false 7 0
  | 97 => g J.toIndex true 0 1
  | 98 => g J.toIndex false 1 1
  | 99 => g J.toIndex false 2 1
  | 100 => g J.toIndex false 3 1
  | 101 => g J.toIndex false 4 1
  | 102 => g J.toIndex false 5 1
  | 103 => g J.toIndex false 6 1
  | 104 => g J.toIndex false 7 1
  | 105 => g J.toIndex true 0 2
  | 106 => g J.toIndex false 1 2
  | 107 => g J.toIndex false 2 2
  | 108 => g J.toIndex false 3 2
  | 109 => g J.toIndex false 4 2
  | 110 => g J.toIndex false 5 2
  | 111 => g J.toIndex false 6 2
  | 112 => g J.toIndex false 7 2
  | 113 => g J.toIndex true 0 3
  | 114 => g J.toIndex false 1 3
  | 115 => g J.toIndex false 2 3
  | 116 => g J.toIndex false 3 3
  | 117 => g J.toIndex false 4 3
  | 118 => g J.toIndex false 5 3
  | 119 => g J.toIndex false 6 3
  | 120 => g J.toIndex false 7 3
  | 121 => g J.toIndex true 0 4
  | 122 => g J.toIndex false 1 4
  | 123 => g J.toIndex false 2 4
  | 124 => g J.toIndex false 3 4
  | 125 => g J.toIndex false 4 4
  | 126 => g J.toIndex false 5 4
  | 127 => g J.toIndex false 6 4
  | 128 => g J.toIndex false 7 4
  | 129 => g J.toIndex true 0 5
  | 130 => g J.toIndex false 1 5
  | 131 => g J.toIndex false 2 5
  | 132 => g J.toIndex false 3 5
  | 133 => g J.toIndex false 4 5
  | 134 => g J.toIndex false 5 5
  | 135 => g J.toIndex false 6 5
  | 136 => g J.toIndex false 7 5
  | 137 => omitAt J.toIndex false 0 1 0
  | 138 => g J.toIndex true 1 0
  | 139 => g J.toIndex true 2 0
  | 140 => g J.toIndex true 3 0
  | 141 => g J.toIndex true 4 0
  | 142 => g J.toIndex true 5 0
  | 143 => g J.toIndex true 6 0
  | 144 => g J.toIndex true 7 0
  | 145 => omitAt J.toIndex false 0 1 1
  | 146 => g J.toIndex true 1 1
  | 147 => g J.toIndex true 2 1
  | 148 => g J.toIndex true 3 1
  | 149 => g J.toIndex true 4 1
  | 150 => g J.toIndex true 5 1
  | 151 => g J.toIndex true 6 1
  | 152 => g J.toIndex true 7 1
  | 153 => omitAt J.toIndex false 0 1 2
  | 154 => g J.toIndex true 1 2
  | 155 => g J.toIndex true 2 2
  | 156 => g J.toIndex true 3 2
  | 157 => g J.toIndex true 4 2
  | 158 => g J.toIndex true 5 2
  | 159 => g J.toIndex true 6 2
  | 160 => g J.toIndex true 7 2
  | 161 => omitAt J.toIndex false 0 1 3
  | 162 => g J.toIndex true 1 3
  | 163 => g J.toIndex true 2 3
  | 164 => g J.toIndex true 3 3
  | 165 => g J.toIndex true 4 3
  | 166 => g J.toIndex true 5 3
  | 167 => g J.toIndex true 6 3
  | 168 => g J.toIndex true 7 3
  | 169 => omitAt J.toIndex false 0 1 4
  | 170 => g J.toIndex true 1 4
  | 171 => g J.toIndex true 2 4
  | 172 => g J.toIndex true 3 4
  | 173 => g J.toIndex true 4 4
  | 174 => g J.toIndex true 5 4
  | 175 => g J.toIndex true 6 4
  | 176 => g J.toIndex true 7 4
  | 177 => omitAt J.toIndex false 0 1 5
  | 178 => g J.toIndex true 1 5
  | 179 => g J.toIndex true 2 5
  | 180 => g J.toIndex true 3 5
  | 181 => g J.toIndex true 4 5
  | 182 => g J.toIndex true 5 5
  | 183 => g J.toIndex true 6 5
  | 184 => g J.toIndex true 7 5
  | 185 => omitAt J.toIndex false 0 2 0
  | 186 => omitAt J.toIndex false 0 2 1
  | 187 => omitAt J.toIndex false 0 2 2
  | 188 => omitAt J.toIndex false 0 2 3
  | 189 => omitAt J.toIndex false 0 2 4
  | 190 => omitAt J.toIndex false 0 2 5
  | 191 => omitAt J.toIndex false 0 3 0
  | 192 => omitAt J.toIndex false 0 3 1
  | 193 => omitAt J.toIndex false 0 3 2
  | 194 => omitAt J.toIndex false 0 3 3
  | 195 => omitAt J.toIndex false 0 3 4
  | 196 => omitAt J.toIndex false 0 3 5
  | 197 => omitAt J.toIndex false 0 4 0
  | 198 => omitAt J.toIndex false 0 4 1
  | 199 => omitAt J.toIndex false 0 4 2
  | 200 => omitAt J.toIndex false 0 4 3
  | 201 => omitAt J.toIndex false 0 4 4
  | 202 => omitAt J.toIndex false 0 4 5
  | 203 => omitAt J.toIndex false 0 5 0
  | 204 => omitAt J.toIndex false 0 5 1
  | 205 => omitAt J.toIndex false 0 5 2
  | 206 => omitAt J.toIndex false 0 5 3
  | 207 => omitAt J.toIndex false 0 5 4
  | 208 => omitAt J.toIndex false 0 5 5
  | 209 => omitAt J.toIndex false 0 6 0
  | 210 => omitAt J.toIndex false 0 6 1
  | 211 => omitAt J.toIndex false 0 6 2
  | 212 => omitAt J.toIndex false 0 6 3
  | 213 => omitAt J.toIndex false 0 6 4
  | 214 => omitAt J.toIndex false 0 6 5
  | 215 => omitAt J.toIndex false 0 7 0
  | 216 => omitAt J.toIndex false 0 7 1
  | 217 => omitAt J.toIndex false 0 7 2
  | 218 => omitAt J.toIndex false 0 7 3
  | 219 => omitAt J.toIndex false 0 7 4
  | 220 => omitAt J.toIndex false 0 7 5
  | 221 => J.r false 1 = 0
  | 222 => J.r false 1 = 1
  | 223 => J.r false 1 = 2
  | 224 => J.r false 1 = 3
  | 225 => J.r false 1 = 4
  | 226 => J.r false 1 = 5
  | 227 => ph J.toIndex false 1 0
  | 228 => ph J.toIndex false 1 1
  | 229 => ph J.toIndex false 1 2
  | 230 => ph J.toIndex false 1 3
  | 231 => ph J.toIndex false 1 4
  | 232 => ph J.toIndex false 1 5
  | 233 => omitAt J.toIndex false 1 0 0
  | 234 => omitAt J.toIndex false 1 0 1
  | 235 => omitAt J.toIndex false 1 0 2
  | 236 => omitAt J.toIndex false 1 0 3
  | 237 => omitAt J.toIndex false 1 0 4
  | 238 => omitAt J.toIndex false 1 0 5
  | 239 => omitAt J.toIndex false 1 2 0
  | 240 => omitAt J.toIndex false 1 2 1
  | 241 => omitAt J.toIndex false 1 2 2
  | 242 => omitAt J.toIndex false 1 2 3
  | 243 => omitAt J.toIndex false 1 2 4
  | 244 => omitAt J.toIndex false 1 2 5
  | 245 => omitAt J.toIndex false 1 3 0
  | 246 => omitAt J.toIndex false 1 3 1
  | 247 => omitAt J.toIndex false 1 3 2
  | 248 => omitAt J.toIndex false 1 3 3
  | 249 => omitAt J.toIndex false 1 3 4
  | 250 => omitAt J.toIndex false 1 3 5
  | 251 => omitAt J.toIndex false 1 4 0
  | 252 => omitAt J.toIndex false 1 4 1
  | 253 => omitAt J.toIndex false 1 4 2
  | 254 => omitAt J.toIndex false 1 4 3
  | 255 => omitAt J.toIndex false 1 4 4
  | 256 => omitAt J.toIndex false 1 4 5
  | 257 => omitAt J.toIndex false 1 5 0
  | 258 => omitAt J.toIndex false 1 5 1
  | 259 => omitAt J.toIndex false 1 5 2
  | 260 => omitAt J.toIndex false 1 5 3
  | 261 => omitAt J.toIndex false 1 5 4
  | 262 => omitAt J.toIndex false 1 5 5
  | 263 => omitAt J.toIndex false 1 6 0
  | 264 => omitAt J.toIndex false 1 6 1
  | 265 => omitAt J.toIndex false 1 6 2
  | 266 => omitAt J.toIndex false 1 6 3
  | 267 => omitAt J.toIndex false 1 6 4
  | 268 => omitAt J.toIndex false 1 6 5
  | 269 => omitAt J.toIndex false 1 7 0
  | 270 => omitAt J.toIndex false 1 7 1
  | 271 => omitAt J.toIndex false 1 7 2
  | 272 => omitAt J.toIndex false 1 7 3
  | 273 => omitAt J.toIndex false 1 7 4
  | 274 => omitAt J.toIndex false 1 7 5
  | 275 => J.r false 2 = 0
  | 276 => J.r false 2 = 1
  | 277 => J.r false 2 = 2
  | 278 => J.r false 2 = 3
  | 279 => J.r false 2 = 4
  | 280 => J.r false 2 = 5
  | 281 => ph J.toIndex false 2 0
  | 282 => ph J.toIndex false 2 1
  | 283 => ph J.toIndex false 2 2
  | 284 => ph J.toIndex false 2 3
  | 285 => ph J.toIndex false 2 4
  | 286 => ph J.toIndex false 2 5
  | 287 => omitAt J.toIndex false 2 0 0
  | 288 => omitAt J.toIndex false 2 0 1
  | 289 => omitAt J.toIndex false 2 0 2
  | 290 => omitAt J.toIndex false 2 0 3
  | 291 => omitAt J.toIndex false 2 0 4
  | 292 => omitAt J.toIndex false 2 0 5
  | 293 => omitAt J.toIndex false 2 1 0
  | 294 => omitAt J.toIndex false 2 1 1
  | 295 => omitAt J.toIndex false 2 1 2
  | 296 => omitAt J.toIndex false 2 1 3
  | 297 => omitAt J.toIndex false 2 1 4
  | 298 => omitAt J.toIndex false 2 1 5
  | 299 => omitAt J.toIndex false 2 3 0
  | 300 => omitAt J.toIndex false 2 3 1
  | 301 => omitAt J.toIndex false 2 3 2
  | 302 => omitAt J.toIndex false 2 3 3
  | 303 => omitAt J.toIndex false 2 3 4
  | 304 => omitAt J.toIndex false 2 3 5
  | 305 => omitAt J.toIndex false 2 4 0
  | 306 => omitAt J.toIndex false 2 4 1
  | 307 => omitAt J.toIndex false 2 4 2
  | 308 => omitAt J.toIndex false 2 4 3
  | 309 => omitAt J.toIndex false 2 4 4
  | 310 => omitAt J.toIndex false 2 4 5
  | 311 => omitAt J.toIndex false 2 5 0
  | 312 => omitAt J.toIndex false 2 5 1
  | 313 => omitAt J.toIndex false 2 5 2
  | 314 => omitAt J.toIndex false 2 5 3
  | 315 => omitAt J.toIndex false 2 5 4
  | 316 => omitAt J.toIndex false 2 5 5
  | 317 => omitAt J.toIndex false 2 6 0
  | 318 => omitAt J.toIndex false 2 6 1
  | 319 => omitAt J.toIndex false 2 6 2
  | 320 => omitAt J.toIndex false 2 6 3
  | 321 => omitAt J.toIndex false 2 6 4
  | 322 => omitAt J.toIndex false 2 6 5
  | 323 => omitAt J.toIndex false 2 7 0
  | 324 => omitAt J.toIndex false 2 7 1
  | 325 => omitAt J.toIndex false 2 7 2
  | 326 => omitAt J.toIndex false 2 7 3
  | 327 => omitAt J.toIndex false 2 7 4
  | 328 => omitAt J.toIndex false 2 7 5
  | 329 => J.r false 3 = 0
  | 330 => J.r false 3 = 1
  | 331 => J.r false 3 = 2
  | 332 => J.r false 3 = 3
  | 333 => J.r false 3 = 4
  | 334 => J.r false 3 = 5
  | 335 => ph J.toIndex false 3 0
  | 336 => ph J.toIndex false 3 1
  | 337 => ph J.toIndex false 3 2
  | 338 => ph J.toIndex false 3 3
  | 339 => ph J.toIndex false 3 4
  | 340 => ph J.toIndex false 3 5
  | 341 => omitAt J.toIndex false 3 0 0
  | 342 => omitAt J.toIndex false 3 0 1
  | 343 => omitAt J.toIndex false 3 0 2
  | 344 => omitAt J.toIndex false 3 0 3
  | 345 => omitAt J.toIndex false 3 0 4
  | 346 => omitAt J.toIndex false 3 0 5
  | 347 => omitAt J.toIndex false 3 1 0
  | 348 => omitAt J.toIndex false 3 1 1
  | 349 => omitAt J.toIndex false 3 1 2
  | 350 => omitAt J.toIndex false 3 1 3
  | 351 => omitAt J.toIndex false 3 1 4
  | 352 => omitAt J.toIndex false 3 1 5
  | 353 => omitAt J.toIndex false 3 2 0
  | 354 => omitAt J.toIndex false 3 2 1
  | 355 => omitAt J.toIndex false 3 2 2
  | 356 => omitAt J.toIndex false 3 2 3
  | 357 => omitAt J.toIndex false 3 2 4
  | 358 => omitAt J.toIndex false 3 2 5
  | 359 => omitAt J.toIndex false 3 4 0
  | 360 => omitAt J.toIndex false 3 4 1
  | 361 => omitAt J.toIndex false 3 4 2
  | 362 => omitAt J.toIndex false 3 4 3
  | 363 => omitAt J.toIndex false 3 4 4
  | 364 => omitAt J.toIndex false 3 4 5
  | 365 => omitAt J.toIndex false 3 5 0
  | 366 => omitAt J.toIndex false 3 5 1
  | 367 => omitAt J.toIndex false 3 5 2
  | 368 => omitAt J.toIndex false 3 5 3
  | 369 => omitAt J.toIndex false 3 5 4
  | 370 => omitAt J.toIndex false 3 5 5
  | 371 => omitAt J.toIndex false 3 6 0
  | 372 => omitAt J.toIndex false 3 6 1
  | 373 => omitAt J.toIndex false 3 6 2
  | 374 => omitAt J.toIndex false 3 6 3
  | 375 => omitAt J.toIndex false 3 6 4
  | 376 => omitAt J.toIndex false 3 6 5
  | 377 => omitAt J.toIndex false 3 7 0
  | 378 => omitAt J.toIndex false 3 7 1
  | 379 => omitAt J.toIndex false 3 7 2
  | 380 => omitAt J.toIndex false 3 7 3
  | 381 => omitAt J.toIndex false 3 7 4
  | 382 => omitAt J.toIndex false 3 7 5
  | 383 => J.r false 4 = 0
  | 384 => J.r false 4 = 1
  | 385 => J.r false 4 = 2
  | 386 => J.r false 4 = 3
  | 387 => J.r false 4 = 4
  | 388 => J.r false 4 = 5
  | 389 => ph J.toIndex false 4 0
  | 390 => ph J.toIndex false 4 1
  | 391 => ph J.toIndex false 4 2
  | 392 => ph J.toIndex false 4 3
  | 393 => ph J.toIndex false 4 4
  | 394 => ph J.toIndex false 4 5
  | 395 => omitAt J.toIndex false 4 0 0
  | 396 => omitAt J.toIndex false 4 0 1
  | 397 => omitAt J.toIndex false 4 0 2
  | 398 => omitAt J.toIndex false 4 0 3
  | 399 => omitAt J.toIndex false 4 0 4
  | 400 => omitAt J.toIndex false 4 0 5
  | 401 => omitAt J.toIndex false 4 1 0
  | 402 => omitAt J.toIndex false 4 1 1
  | 403 => omitAt J.toIndex false 4 1 2
  | 404 => omitAt J.toIndex false 4 1 3
  | 405 => omitAt J.toIndex false 4 1 4
  | 406 => omitAt J.toIndex false 4 1 5
  | 407 => omitAt J.toIndex false 4 2 0
  | 408 => omitAt J.toIndex false 4 2 1
  | 409 => omitAt J.toIndex false 4 2 2
  | 410 => omitAt J.toIndex false 4 2 3
  | 411 => omitAt J.toIndex false 4 2 4
  | 412 => omitAt J.toIndex false 4 2 5
  | 413 => omitAt J.toIndex false 4 3 0
  | 414 => omitAt J.toIndex false 4 3 1
  | 415 => omitAt J.toIndex false 4 3 2
  | 416 => omitAt J.toIndex false 4 3 3
  | 417 => omitAt J.toIndex false 4 3 4
  | 418 => omitAt J.toIndex false 4 3 5
  | 419 => omitAt J.toIndex false 4 5 0
  | 420 => omitAt J.toIndex false 4 5 1
  | 421 => omitAt J.toIndex false 4 5 2
  | 422 => omitAt J.toIndex false 4 5 3
  | 423 => omitAt J.toIndex false 4 5 4
  | 424 => omitAt J.toIndex false 4 5 5
  | 425 => omitAt J.toIndex false 4 6 0
  | 426 => omitAt J.toIndex false 4 6 1
  | 427 => omitAt J.toIndex false 4 6 2
  | 428 => omitAt J.toIndex false 4 6 3
  | 429 => omitAt J.toIndex false 4 6 4
  | 430 => omitAt J.toIndex false 4 6 5
  | 431 => omitAt J.toIndex false 4 7 0
  | 432 => omitAt J.toIndex false 4 7 1
  | 433 => omitAt J.toIndex false 4 7 2
  | 434 => omitAt J.toIndex false 4 7 3
  | 435 => omitAt J.toIndex false 4 7 4
  | 436 => omitAt J.toIndex false 4 7 5
  | 437 => J.r false 5 = 0
  | 438 => J.r false 5 = 1
  | 439 => J.r false 5 = 2
  | 440 => J.r false 5 = 3
  | 441 => J.r false 5 = 4
  | 442 => J.r false 5 = 5
  | 443 => ph J.toIndex false 5 0
  | 444 => ph J.toIndex false 5 1
  | 445 => ph J.toIndex false 5 2
  | 446 => ph J.toIndex false 5 3
  | 447 => ph J.toIndex false 5 4
  | 448 => ph J.toIndex false 5 5
  | 449 => omitAt J.toIndex false 5 0 0
  | 450 => omitAt J.toIndex false 5 0 1
  | 451 => omitAt J.toIndex false 5 0 2
  | 452 => omitAt J.toIndex false 5 0 3
  | 453 => omitAt J.toIndex false 5 0 4
  | 454 => omitAt J.toIndex false 5 0 5
  | 455 => omitAt J.toIndex false 5 1 0
  | 456 => omitAt J.toIndex false 5 1 1
  | 457 => omitAt J.toIndex false 5 1 2
  | 458 => omitAt J.toIndex false 5 1 3
  | 459 => omitAt J.toIndex false 5 1 4
  | 460 => omitAt J.toIndex false 5 1 5
  | 461 => omitAt J.toIndex false 5 2 0
  | 462 => omitAt J.toIndex false 5 2 1
  | 463 => omitAt J.toIndex false 5 2 2
  | 464 => omitAt J.toIndex false 5 2 3
  | 465 => omitAt J.toIndex false 5 2 4
  | 466 => omitAt J.toIndex false 5 2 5
  | 467 => omitAt J.toIndex false 5 3 0
  | 468 => omitAt J.toIndex false 5 3 1
  | 469 => omitAt J.toIndex false 5 3 2
  | 470 => omitAt J.toIndex false 5 3 3
  | 471 => omitAt J.toIndex false 5 3 4
  | 472 => omitAt J.toIndex false 5 3 5
  | 473 => omitAt J.toIndex false 5 4 0
  | 474 => omitAt J.toIndex false 5 4 1
  | 475 => omitAt J.toIndex false 5 4 2
  | 476 => omitAt J.toIndex false 5 4 3
  | 477 => omitAt J.toIndex false 5 4 4
  | 478 => omitAt J.toIndex false 5 4 5
  | 479 => omitAt J.toIndex false 5 6 0
  | 480 => omitAt J.toIndex false 5 6 1
  | 481 => omitAt J.toIndex false 5 6 2
  | 482 => omitAt J.toIndex false 5 6 3
  | 483 => omitAt J.toIndex false 5 6 4
  | 484 => omitAt J.toIndex false 5 6 5
  | 485 => omitAt J.toIndex false 5 7 0
  | 486 => omitAt J.toIndex false 5 7 1
  | 487 => omitAt J.toIndex false 5 7 2
  | 488 => omitAt J.toIndex false 5 7 3
  | 489 => omitAt J.toIndex false 5 7 4
  | 490 => omitAt J.toIndex false 5 7 5
  | 491 => J.r false 6 = 0
  | 492 => J.r false 6 = 1
  | 493 => J.r false 6 = 2
  | 494 => J.r false 6 = 3
  | 495 => J.r false 6 = 4
  | 496 => J.r false 6 = 5
  | 497 => ph J.toIndex false 6 0
  | 498 => ph J.toIndex false 6 1
  | 499 => ph J.toIndex false 6 2
  | 500 => ph J.toIndex false 6 3
  | 501 => ph J.toIndex false 6 4
  | 502 => ph J.toIndex false 6 5
  | 503 => omitAt J.toIndex false 6 0 0
  | 504 => omitAt J.toIndex false 6 0 1
  | 505 => omitAt J.toIndex false 6 0 2
  | 506 => omitAt J.toIndex false 6 0 3
  | 507 => omitAt J.toIndex false 6 0 4
  | 508 => omitAt J.toIndex false 6 0 5
  | 509 => omitAt J.toIndex false 6 1 0
  | 510 => omitAt J.toIndex false 6 1 1
  | 511 => omitAt J.toIndex false 6 1 2
  | 512 => omitAt J.toIndex false 6 1 3
  | 513 => omitAt J.toIndex false 6 1 4
  | 514 => omitAt J.toIndex false 6 1 5
  | 515 => omitAt J.toIndex false 6 2 0
  | 516 => omitAt J.toIndex false 6 2 1
  | 517 => omitAt J.toIndex false 6 2 2
  | 518 => omitAt J.toIndex false 6 2 3
  | 519 => omitAt J.toIndex false 6 2 4
  | 520 => omitAt J.toIndex false 6 2 5
  | 521 => omitAt J.toIndex false 6 3 0
  | 522 => omitAt J.toIndex false 6 3 1
  | 523 => omitAt J.toIndex false 6 3 2
  | 524 => omitAt J.toIndex false 6 3 3
  | 525 => omitAt J.toIndex false 6 3 4
  | 526 => omitAt J.toIndex false 6 3 5
  | 527 => omitAt J.toIndex false 6 4 0
  | 528 => omitAt J.toIndex false 6 4 1
  | 529 => omitAt J.toIndex false 6 4 2
  | 530 => omitAt J.toIndex false 6 4 3
  | 531 => omitAt J.toIndex false 6 4 4
  | 532 => omitAt J.toIndex false 6 4 5
  | 533 => omitAt J.toIndex false 6 5 0
  | 534 => omitAt J.toIndex false 6 5 1
  | 535 => omitAt J.toIndex false 6 5 2
  | 536 => omitAt J.toIndex false 6 5 3
  | 537 => omitAt J.toIndex false 6 5 4
  | 538 => omitAt J.toIndex false 6 5 5
  | 539 => omitAt J.toIndex false 6 7 0
  | 540 => omitAt J.toIndex false 6 7 1
  | 541 => omitAt J.toIndex false 6 7 2
  | 542 => omitAt J.toIndex false 6 7 3
  | 543 => omitAt J.toIndex false 6 7 4
  | 544 => omitAt J.toIndex false 6 7 5
  | 545 => J.r false 7 = 0
  | 546 => J.r false 7 = 1
  | 547 => J.r false 7 = 2
  | 548 => J.r false 7 = 3
  | 549 => J.r false 7 = 4
  | 550 => J.r false 7 = 5
  | 551 => ph J.toIndex false 7 0
  | 552 => ph J.toIndex false 7 1
  | 553 => ph J.toIndex false 7 2
  | 554 => ph J.toIndex false 7 3
  | 555 => ph J.toIndex false 7 4
  | 556 => ph J.toIndex false 7 5
  | 557 => omitAt J.toIndex false 7 0 0
  | 558 => omitAt J.toIndex false 7 0 1
  | 559 => omitAt J.toIndex false 7 0 2
  | 560 => omitAt J.toIndex false 7 0 3
  | 561 => omitAt J.toIndex false 7 0 4
  | 562 => omitAt J.toIndex false 7 0 5
  | 563 => omitAt J.toIndex false 7 1 0
  | 564 => omitAt J.toIndex false 7 1 1
  | 565 => omitAt J.toIndex false 7 1 2
  | 566 => omitAt J.toIndex false 7 1 3
  | 567 => omitAt J.toIndex false 7 1 4
  | 568 => omitAt J.toIndex false 7 1 5
  | 569 => omitAt J.toIndex false 7 2 0
  | 570 => omitAt J.toIndex false 7 2 1
  | 571 => omitAt J.toIndex false 7 2 2
  | 572 => omitAt J.toIndex false 7 2 3
  | 573 => omitAt J.toIndex false 7 2 4
  | 574 => omitAt J.toIndex false 7 2 5
  | 575 => omitAt J.toIndex false 7 3 0
  | 576 => omitAt J.toIndex false 7 3 1
  | 577 => omitAt J.toIndex false 7 3 2
  | 578 => omitAt J.toIndex false 7 3 3
  | 579 => omitAt J.toIndex false 7 3 4
  | 580 => omitAt J.toIndex false 7 3 5
  | 581 => omitAt J.toIndex false 7 4 0
  | 582 => omitAt J.toIndex false 7 4 1
  | 583 => omitAt J.toIndex false 7 4 2
  | 584 => omitAt J.toIndex false 7 4 3
  | 585 => omitAt J.toIndex false 7 4 4
  | 586 => omitAt J.toIndex false 7 4 5
  | 587 => omitAt J.toIndex false 7 5 0
  | 588 => omitAt J.toIndex false 7 5 1
  | 589 => omitAt J.toIndex false 7 5 2
  | 590 => omitAt J.toIndex false 7 5 3
  | 591 => omitAt J.toIndex false 7 5 4
  | 592 => omitAt J.toIndex false 7 5 5
  | 593 => omitAt J.toIndex false 7 6 0
  | 594 => omitAt J.toIndex false 7 6 1
  | 595 => omitAt J.toIndex false 7 6 2
  | 596 => omitAt J.toIndex false 7 6 3
  | 597 => omitAt J.toIndex false 7 6 4
  | 598 => omitAt J.toIndex false 7 6 5
  | 600 => pure J.toIndex true 0
  | 602 => pure J.toIndex true 1
  | 604 => pure J.toIndex true 2
  | 606 => pure J.toIndex true 3
  | 608 => pure J.toIndex true 4
  | 610 => pure J.toIndex true 5
  | 617 => J.r true 0 = 0
  | 618 => J.r true 0 = 1
  | 619 => J.r true 0 = 2
  | 620 => J.r true 0 = 3
  | 621 => J.r true 0 = 4
  | 622 => J.r true 0 = 5
  | 623 => ph J.toIndex true 0 0
  | 624 => ph J.toIndex true 0 1
  | 625 => ph J.toIndex true 0 2
  | 626 => ph J.toIndex true 0 3
  | 627 => ph J.toIndex true 0 4
  | 628 => ph J.toIndex true 0 5
  | 629 => omitAt J.toIndex true 0 1 0
  | 630 => omitAt J.toIndex true 0 1 1
  | 631 => omitAt J.toIndex true 0 1 2
  | 632 => omitAt J.toIndex true 0 1 3
  | 633 => omitAt J.toIndex true 0 1 4
  | 634 => omitAt J.toIndex true 0 1 5
  | 635 => omitAt J.toIndex true 0 2 0
  | 636 => omitAt J.toIndex true 0 2 1
  | 637 => omitAt J.toIndex true 0 2 2
  | 638 => omitAt J.toIndex true 0 2 3
  | 639 => omitAt J.toIndex true 0 2 4
  | 640 => omitAt J.toIndex true 0 2 5
  | 641 => omitAt J.toIndex true 0 3 0
  | 642 => omitAt J.toIndex true 0 3 1
  | 643 => omitAt J.toIndex true 0 3 2
  | 644 => omitAt J.toIndex true 0 3 3
  | 645 => omitAt J.toIndex true 0 3 4
  | 646 => omitAt J.toIndex true 0 3 5
  | 647 => omitAt J.toIndex true 0 4 0
  | 648 => omitAt J.toIndex true 0 4 1
  | 649 => omitAt J.toIndex true 0 4 2
  | 650 => omitAt J.toIndex true 0 4 3
  | 651 => omitAt J.toIndex true 0 4 4
  | 652 => omitAt J.toIndex true 0 4 5
  | 653 => omitAt J.toIndex true 0 5 0
  | 654 => omitAt J.toIndex true 0 5 1
  | 655 => omitAt J.toIndex true 0 5 2
  | 656 => omitAt J.toIndex true 0 5 3
  | 657 => omitAt J.toIndex true 0 5 4
  | 658 => omitAt J.toIndex true 0 5 5
  | 659 => omitAt J.toIndex true 0 6 0
  | 660 => omitAt J.toIndex true 0 6 1
  | 661 => omitAt J.toIndex true 0 6 2
  | 662 => omitAt J.toIndex true 0 6 3
  | 663 => omitAt J.toIndex true 0 6 4
  | 664 => omitAt J.toIndex true 0 6 5
  | 665 => omitAt J.toIndex true 0 7 0
  | 666 => omitAt J.toIndex true 0 7 1
  | 667 => omitAt J.toIndex true 0 7 2
  | 668 => omitAt J.toIndex true 0 7 3
  | 669 => omitAt J.toIndex true 0 7 4
  | 670 => omitAt J.toIndex true 0 7 5
  | 671 => J.r true 1 = 0
  | 672 => J.r true 1 = 1
  | 673 => J.r true 1 = 2
  | 674 => J.r true 1 = 3
  | 675 => J.r true 1 = 4
  | 676 => J.r true 1 = 5
  | 677 => ph J.toIndex true 1 0
  | 678 => ph J.toIndex true 1 1
  | 679 => ph J.toIndex true 1 2
  | 680 => ph J.toIndex true 1 3
  | 681 => ph J.toIndex true 1 4
  | 682 => ph J.toIndex true 1 5
  | 683 => omitAt J.toIndex true 1 0 0
  | 684 => omitAt J.toIndex true 1 0 1
  | 685 => omitAt J.toIndex true 1 0 2
  | 686 => omitAt J.toIndex true 1 0 3
  | 687 => omitAt J.toIndex true 1 0 4
  | 688 => omitAt J.toIndex true 1 0 5
  | 689 => omitAt J.toIndex true 1 2 0
  | 690 => omitAt J.toIndex true 1 2 1
  | 691 => omitAt J.toIndex true 1 2 2
  | 692 => omitAt J.toIndex true 1 2 3
  | 693 => omitAt J.toIndex true 1 2 4
  | 694 => omitAt J.toIndex true 1 2 5
  | 695 => omitAt J.toIndex true 1 3 0
  | 696 => omitAt J.toIndex true 1 3 1
  | 697 => omitAt J.toIndex true 1 3 2
  | 698 => omitAt J.toIndex true 1 3 3
  | 699 => omitAt J.toIndex true 1 3 4
  | 700 => omitAt J.toIndex true 1 3 5
  | 701 => omitAt J.toIndex true 1 4 0
  | 702 => omitAt J.toIndex true 1 4 1
  | 703 => omitAt J.toIndex true 1 4 2
  | 704 => omitAt J.toIndex true 1 4 3
  | 705 => omitAt J.toIndex true 1 4 4
  | 706 => omitAt J.toIndex true 1 4 5
  | 707 => omitAt J.toIndex true 1 5 0
  | 708 => omitAt J.toIndex true 1 5 1
  | 709 => omitAt J.toIndex true 1 5 2
  | 710 => omitAt J.toIndex true 1 5 3
  | 711 => omitAt J.toIndex true 1 5 4
  | 712 => omitAt J.toIndex true 1 5 5
  | 713 => omitAt J.toIndex true 1 6 0
  | 714 => omitAt J.toIndex true 1 6 1
  | 715 => omitAt J.toIndex true 1 6 2
  | 716 => omitAt J.toIndex true 1 6 3
  | 717 => omitAt J.toIndex true 1 6 4
  | 718 => omitAt J.toIndex true 1 6 5
  | 719 => omitAt J.toIndex true 1 7 0
  | 720 => omitAt J.toIndex true 1 7 1
  | 721 => omitAt J.toIndex true 1 7 2
  | 722 => omitAt J.toIndex true 1 7 3
  | 723 => omitAt J.toIndex true 1 7 4
  | 724 => omitAt J.toIndex true 1 7 5
  | 725 => J.r true 2 = 0
  | 726 => J.r true 2 = 1
  | 727 => J.r true 2 = 2
  | 728 => J.r true 2 = 3
  | 729 => J.r true 2 = 4
  | 730 => J.r true 2 = 5
  | 731 => ph J.toIndex true 2 0
  | 732 => ph J.toIndex true 2 1
  | 733 => ph J.toIndex true 2 2
  | 734 => ph J.toIndex true 2 3
  | 735 => ph J.toIndex true 2 4
  | 736 => ph J.toIndex true 2 5
  | 737 => omitAt J.toIndex true 2 0 0
  | 738 => omitAt J.toIndex true 2 0 1
  | 739 => omitAt J.toIndex true 2 0 2
  | 740 => omitAt J.toIndex true 2 0 3
  | 741 => omitAt J.toIndex true 2 0 4
  | 742 => omitAt J.toIndex true 2 0 5
  | 743 => omitAt J.toIndex true 2 1 0
  | 744 => omitAt J.toIndex true 2 1 1
  | 745 => omitAt J.toIndex true 2 1 2
  | 746 => omitAt J.toIndex true 2 1 3
  | 747 => omitAt J.toIndex true 2 1 4
  | 748 => omitAt J.toIndex true 2 1 5
  | 749 => omitAt J.toIndex true 2 3 0
  | 750 => omitAt J.toIndex true 2 3 1
  | 751 => omitAt J.toIndex true 2 3 2
  | 752 => omitAt J.toIndex true 2 3 3
  | 753 => omitAt J.toIndex true 2 3 4
  | 754 => omitAt J.toIndex true 2 3 5
  | 755 => omitAt J.toIndex true 2 4 0
  | 756 => omitAt J.toIndex true 2 4 1
  | 757 => omitAt J.toIndex true 2 4 2
  | 758 => omitAt J.toIndex true 2 4 3
  | 759 => omitAt J.toIndex true 2 4 4
  | 760 => omitAt J.toIndex true 2 4 5
  | 761 => omitAt J.toIndex true 2 5 0
  | 762 => omitAt J.toIndex true 2 5 1
  | 763 => omitAt J.toIndex true 2 5 2
  | 764 => omitAt J.toIndex true 2 5 3
  | 765 => omitAt J.toIndex true 2 5 4
  | 766 => omitAt J.toIndex true 2 5 5
  | 767 => omitAt J.toIndex true 2 6 0
  | 768 => omitAt J.toIndex true 2 6 1
  | 769 => omitAt J.toIndex true 2 6 2
  | 770 => omitAt J.toIndex true 2 6 3
  | 771 => omitAt J.toIndex true 2 6 4
  | 772 => omitAt J.toIndex true 2 6 5
  | 773 => omitAt J.toIndex true 2 7 0
  | 774 => omitAt J.toIndex true 2 7 1
  | 775 => omitAt J.toIndex true 2 7 2
  | 776 => omitAt J.toIndex true 2 7 3
  | 777 => omitAt J.toIndex true 2 7 4
  | 778 => omitAt J.toIndex true 2 7 5
  | 779 => J.r true 3 = 0
  | 780 => J.r true 3 = 1
  | 781 => J.r true 3 = 2
  | 782 => J.r true 3 = 3
  | 783 => J.r true 3 = 4
  | 784 => J.r true 3 = 5
  | 785 => ph J.toIndex true 3 0
  | 786 => ph J.toIndex true 3 1
  | 787 => ph J.toIndex true 3 2
  | 788 => ph J.toIndex true 3 3
  | 789 => ph J.toIndex true 3 4
  | 790 => ph J.toIndex true 3 5
  | 791 => omitAt J.toIndex true 3 0 0
  | 792 => omitAt J.toIndex true 3 0 1
  | 793 => omitAt J.toIndex true 3 0 2
  | 794 => omitAt J.toIndex true 3 0 3
  | 795 => omitAt J.toIndex true 3 0 4
  | 796 => omitAt J.toIndex true 3 0 5
  | 797 => omitAt J.toIndex true 3 1 0
  | 798 => omitAt J.toIndex true 3 1 1
  | 799 => omitAt J.toIndex true 3 1 2
  | 800 => omitAt J.toIndex true 3 1 3
  | 801 => omitAt J.toIndex true 3 1 4
  | 802 => omitAt J.toIndex true 3 1 5
  | 803 => omitAt J.toIndex true 3 2 0
  | 804 => omitAt J.toIndex true 3 2 1
  | 805 => omitAt J.toIndex true 3 2 2
  | 806 => omitAt J.toIndex true 3 2 3
  | 807 => omitAt J.toIndex true 3 2 4
  | 808 => omitAt J.toIndex true 3 2 5
  | 809 => omitAt J.toIndex true 3 4 0
  | 810 => omitAt J.toIndex true 3 4 1
  | 811 => omitAt J.toIndex true 3 4 2
  | 812 => omitAt J.toIndex true 3 4 3
  | 813 => omitAt J.toIndex true 3 4 4
  | 814 => omitAt J.toIndex true 3 4 5
  | 815 => omitAt J.toIndex true 3 5 0
  | 816 => omitAt J.toIndex true 3 5 1
  | 817 => omitAt J.toIndex true 3 5 2
  | 818 => omitAt J.toIndex true 3 5 3
  | 819 => omitAt J.toIndex true 3 5 4
  | 820 => omitAt J.toIndex true 3 5 5
  | 821 => omitAt J.toIndex true 3 6 0
  | 822 => omitAt J.toIndex true 3 6 1
  | 823 => omitAt J.toIndex true 3 6 2
  | 824 => omitAt J.toIndex true 3 6 3
  | 825 => omitAt J.toIndex true 3 6 4
  | 826 => omitAt J.toIndex true 3 6 5
  | 827 => omitAt J.toIndex true 3 7 0
  | 828 => omitAt J.toIndex true 3 7 1
  | 829 => omitAt J.toIndex true 3 7 2
  | 830 => omitAt J.toIndex true 3 7 3
  | 831 => omitAt J.toIndex true 3 7 4
  | 832 => omitAt J.toIndex true 3 7 5
  | 833 => J.r true 4 = 0
  | 834 => J.r true 4 = 1
  | 835 => J.r true 4 = 2
  | 836 => J.r true 4 = 3
  | 837 => J.r true 4 = 4
  | 838 => J.r true 4 = 5
  | 839 => ph J.toIndex true 4 0
  | 840 => ph J.toIndex true 4 1
  | 841 => ph J.toIndex true 4 2
  | 842 => ph J.toIndex true 4 3
  | 843 => ph J.toIndex true 4 4
  | 844 => ph J.toIndex true 4 5
  | 845 => omitAt J.toIndex true 4 0 0
  | 846 => omitAt J.toIndex true 4 0 1
  | 847 => omitAt J.toIndex true 4 0 2
  | 848 => omitAt J.toIndex true 4 0 3
  | 849 => omitAt J.toIndex true 4 0 4
  | 850 => omitAt J.toIndex true 4 0 5
  | 851 => omitAt J.toIndex true 4 1 0
  | 852 => omitAt J.toIndex true 4 1 1
  | 853 => omitAt J.toIndex true 4 1 2
  | 854 => omitAt J.toIndex true 4 1 3
  | 855 => omitAt J.toIndex true 4 1 4
  | 856 => omitAt J.toIndex true 4 1 5
  | 857 => omitAt J.toIndex true 4 2 0
  | 858 => omitAt J.toIndex true 4 2 1
  | 859 => omitAt J.toIndex true 4 2 2
  | 860 => omitAt J.toIndex true 4 2 3
  | 861 => omitAt J.toIndex true 4 2 4
  | 862 => omitAt J.toIndex true 4 2 5
  | 863 => omitAt J.toIndex true 4 3 0
  | 864 => omitAt J.toIndex true 4 3 1
  | 865 => omitAt J.toIndex true 4 3 2
  | 866 => omitAt J.toIndex true 4 3 3
  | 867 => omitAt J.toIndex true 4 3 4
  | 868 => omitAt J.toIndex true 4 3 5
  | 869 => omitAt J.toIndex true 4 5 0
  | 870 => omitAt J.toIndex true 4 5 1
  | 871 => omitAt J.toIndex true 4 5 2
  | 872 => omitAt J.toIndex true 4 5 3
  | 873 => omitAt J.toIndex true 4 5 4
  | 874 => omitAt J.toIndex true 4 5 5
  | 875 => omitAt J.toIndex true 4 6 0
  | 876 => omitAt J.toIndex true 4 6 1
  | 877 => omitAt J.toIndex true 4 6 2
  | 878 => omitAt J.toIndex true 4 6 3
  | 879 => omitAt J.toIndex true 4 6 4
  | 880 => omitAt J.toIndex true 4 6 5
  | 881 => omitAt J.toIndex true 4 7 0
  | 882 => omitAt J.toIndex true 4 7 1
  | 883 => omitAt J.toIndex true 4 7 2
  | 884 => omitAt J.toIndex true 4 7 3
  | 885 => omitAt J.toIndex true 4 7 4
  | 886 => omitAt J.toIndex true 4 7 5
  | 887 => J.r true 5 = 0
  | 888 => J.r true 5 = 1
  | 889 => J.r true 5 = 2
  | 890 => J.r true 5 = 3
  | 891 => J.r true 5 = 4
  | 892 => J.r true 5 = 5
  | 893 => ph J.toIndex true 5 0
  | 894 => ph J.toIndex true 5 1
  | 895 => ph J.toIndex true 5 2
  | 896 => ph J.toIndex true 5 3
  | 897 => ph J.toIndex true 5 4
  | 898 => ph J.toIndex true 5 5
  | 899 => omitAt J.toIndex true 5 0 0
  | 900 => omitAt J.toIndex true 5 0 1
  | 901 => omitAt J.toIndex true 5 0 2
  | 902 => omitAt J.toIndex true 5 0 3
  | 903 => omitAt J.toIndex true 5 0 4
  | 904 => omitAt J.toIndex true 5 0 5
  | 905 => omitAt J.toIndex true 5 1 0
  | 906 => omitAt J.toIndex true 5 1 1
  | 907 => omitAt J.toIndex true 5 1 2
  | 908 => omitAt J.toIndex true 5 1 3
  | 909 => omitAt J.toIndex true 5 1 4
  | 910 => omitAt J.toIndex true 5 1 5
  | 911 => omitAt J.toIndex true 5 2 0
  | 912 => omitAt J.toIndex true 5 2 1
  | 913 => omitAt J.toIndex true 5 2 2
  | 914 => omitAt J.toIndex true 5 2 3
  | 915 => omitAt J.toIndex true 5 2 4
  | 916 => omitAt J.toIndex true 5 2 5
  | 917 => omitAt J.toIndex true 5 3 0
  | 918 => omitAt J.toIndex true 5 3 1
  | 919 => omitAt J.toIndex true 5 3 2
  | 920 => omitAt J.toIndex true 5 3 3
  | 921 => omitAt J.toIndex true 5 3 4
  | 922 => omitAt J.toIndex true 5 3 5
  | 923 => omitAt J.toIndex true 5 4 0
  | 924 => omitAt J.toIndex true 5 4 1
  | 925 => omitAt J.toIndex true 5 4 2
  | 926 => omitAt J.toIndex true 5 4 3
  | 927 => omitAt J.toIndex true 5 4 4
  | 928 => omitAt J.toIndex true 5 4 5
  | 929 => omitAt J.toIndex true 5 6 0
  | 930 => omitAt J.toIndex true 5 6 1
  | 931 => omitAt J.toIndex true 5 6 2
  | 932 => omitAt J.toIndex true 5 6 3
  | 933 => omitAt J.toIndex true 5 6 4
  | 934 => omitAt J.toIndex true 5 6 5
  | 935 => omitAt J.toIndex true 5 7 0
  | 936 => omitAt J.toIndex true 5 7 1
  | 937 => omitAt J.toIndex true 5 7 2
  | 938 => omitAt J.toIndex true 5 7 3
  | 939 => omitAt J.toIndex true 5 7 4
  | 940 => omitAt J.toIndex true 5 7 5
  | 941 => J.r true 6 = 0
  | 942 => J.r true 6 = 1
  | 943 => J.r true 6 = 2
  | 944 => J.r true 6 = 3
  | 945 => J.r true 6 = 4
  | 946 => J.r true 6 = 5
  | 947 => ph J.toIndex true 6 0
  | 948 => ph J.toIndex true 6 1
  | 949 => ph J.toIndex true 6 2
  | 950 => ph J.toIndex true 6 3
  | 951 => ph J.toIndex true 6 4
  | 952 => ph J.toIndex true 6 5
  | 953 => omitAt J.toIndex true 6 0 0
  | 954 => omitAt J.toIndex true 6 0 1
  | 955 => omitAt J.toIndex true 6 0 2
  | 956 => omitAt J.toIndex true 6 0 3
  | 957 => omitAt J.toIndex true 6 0 4
  | 958 => omitAt J.toIndex true 6 0 5
  | 959 => omitAt J.toIndex true 6 1 0
  | 960 => omitAt J.toIndex true 6 1 1
  | 961 => omitAt J.toIndex true 6 1 2
  | 962 => omitAt J.toIndex true 6 1 3
  | 963 => omitAt J.toIndex true 6 1 4
  | 964 => omitAt J.toIndex true 6 1 5
  | 965 => omitAt J.toIndex true 6 2 0
  | 966 => omitAt J.toIndex true 6 2 1
  | 967 => omitAt J.toIndex true 6 2 2
  | 968 => omitAt J.toIndex true 6 2 3
  | 969 => omitAt J.toIndex true 6 2 4
  | 970 => omitAt J.toIndex true 6 2 5
  | 971 => omitAt J.toIndex true 6 3 0
  | 972 => omitAt J.toIndex true 6 3 1
  | 973 => omitAt J.toIndex true 6 3 2
  | 974 => omitAt J.toIndex true 6 3 3
  | 975 => omitAt J.toIndex true 6 3 4
  | 976 => omitAt J.toIndex true 6 3 5
  | 977 => omitAt J.toIndex true 6 4 0
  | 978 => omitAt J.toIndex true 6 4 1
  | 979 => omitAt J.toIndex true 6 4 2
  | 980 => omitAt J.toIndex true 6 4 3
  | 981 => omitAt J.toIndex true 6 4 4
  | 982 => omitAt J.toIndex true 6 4 5
  | 983 => omitAt J.toIndex true 6 5 0
  | 984 => omitAt J.toIndex true 6 5 1
  | 985 => omitAt J.toIndex true 6 5 2
  | 986 => omitAt J.toIndex true 6 5 3
  | 987 => omitAt J.toIndex true 6 5 4
  | 988 => omitAt J.toIndex true 6 5 5
  | 989 => omitAt J.toIndex true 6 7 0
  | 990 => omitAt J.toIndex true 6 7 1
  | 991 => omitAt J.toIndex true 6 7 2
  | 992 => omitAt J.toIndex true 6 7 3
  | 993 => omitAt J.toIndex true 6 7 4
  | 994 => omitAt J.toIndex true 6 7 5
  | 995 => J.r true 7 = 0
  | 996 => J.r true 7 = 1
  | 997 => J.r true 7 = 2
  | 998 => J.r true 7 = 3
  | 999 => J.r true 7 = 4
  | 1000 => J.r true 7 = 5
  | 1001 => ph J.toIndex true 7 0
  | 1002 => ph J.toIndex true 7 1
  | 1003 => ph J.toIndex true 7 2
  | 1004 => ph J.toIndex true 7 3
  | 1005 => ph J.toIndex true 7 4
  | 1006 => ph J.toIndex true 7 5
  | 1007 => omitAt J.toIndex true 7 0 0
  | 1008 => omitAt J.toIndex true 7 0 1
  | 1009 => omitAt J.toIndex true 7 0 2
  | 1010 => omitAt J.toIndex true 7 0 3
  | 1011 => omitAt J.toIndex true 7 0 4
  | 1012 => omitAt J.toIndex true 7 0 5
  | 1013 => omitAt J.toIndex true 7 1 0
  | 1014 => omitAt J.toIndex true 7 1 1
  | 1015 => omitAt J.toIndex true 7 1 2
  | 1016 => omitAt J.toIndex true 7 1 3
  | 1017 => omitAt J.toIndex true 7 1 4
  | 1018 => omitAt J.toIndex true 7 1 5
  | 1019 => omitAt J.toIndex true 7 2 0
  | 1020 => omitAt J.toIndex true 7 2 1
  | 1021 => omitAt J.toIndex true 7 2 2
  | 1022 => omitAt J.toIndex true 7 2 3
  | 1023 => omitAt J.toIndex true 7 2 4
  | 1024 => omitAt J.toIndex true 7 2 5
  | 1025 => omitAt J.toIndex true 7 3 0
  | 1026 => omitAt J.toIndex true 7 3 1
  | 1027 => omitAt J.toIndex true 7 3 2
  | 1028 => omitAt J.toIndex true 7 3 3
  | 1029 => omitAt J.toIndex true 7 3 4
  | 1030 => omitAt J.toIndex true 7 3 5
  | 1031 => omitAt J.toIndex true 7 4 0
  | 1032 => omitAt J.toIndex true 7 4 1
  | 1033 => omitAt J.toIndex true 7 4 2
  | 1034 => omitAt J.toIndex true 7 4 3
  | 1035 => omitAt J.toIndex true 7 4 4
  | 1036 => omitAt J.toIndex true 7 4 5
  | 1037 => omitAt J.toIndex true 7 5 0
  | 1038 => omitAt J.toIndex true 7 5 1
  | 1039 => omitAt J.toIndex true 7 5 2
  | 1040 => omitAt J.toIndex true 7 5 3
  | 1041 => omitAt J.toIndex true 7 5 4
  | 1042 => omitAt J.toIndex true 7 5 5
  | 1043 => omitAt J.toIndex true 7 6 0
  | 1044 => omitAt J.toIndex true 7 6 1
  | 1045 => omitAt J.toIndex true 7 6 2
  | 1046 => omitAt J.toIndex true 7 6 3
  | 1047 => omitAt J.toIndex true 7 6 4
  | 1048 => omitAt J.toIndex true 7 6 5
  | _ => False
theorem cutPPPPPP {P0 P1 P2 P3 P4 P5 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (False.elim (bad a0 a1 a2 a3 a4 a5)) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

theorem cutPPPPPPP {P0 P1 P2 P3 P4 P5 P6 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → ¬ P5 → ¬ P6 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (if a5 : ¬ P5 then (if a6 : ¬ P6 then (False.elim (bad a0 a1 a2 a3 a4 a5 a6)) else (let z := a6; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))))) else (let z := a5; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))))) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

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
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨8,0,0⟩ : Shape)) (d p r) (hp : p < (⟨8,0,0⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨8,0,0⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 6 ∨ (6 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨8,0,0⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 6 ∨ (6 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 6, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.PB800Trace
