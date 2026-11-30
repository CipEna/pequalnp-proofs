import PEqualNP.Research.L_meta_8101.L_meta_8101_CorePairOrdering
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710TraceInput
namespace Cached8101.CP710Trace
open CorePair
set_option linter.unusedVariables false
set_option maxRecDepth 8000
def value {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,0⟩ : Shape)) (n : Nat) : Prop := match n with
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
  | 50 => edge J.toIndex 7 0
  | 51 => edge J.toIndex 7 1
  | 52 => edge J.toIndex 7 2
  | 53 => edge J.toIndex 7 3
  | 54 => edge J.toIndex 7 4
  | 55 => edge J.toIndex 7 5
  | 56 => edge J.toIndex 7 6
  | 57 => g J.toIndex false 0 5
  | 58 => g J.toIndex false 1 5
  | 59 => g J.toIndex false 2 5
  | 60 => g J.toIndex false 3 5
  | 61 => g J.toIndex false 4 5
  | 62 => g J.toIndex false 5 5
  | 63 => g J.toIndex false 6 5
  | 64 => g J.toIndex false 7 5
  | 65 => g J.toIndex false 0 1
  | 66 => J.r false 0 = 0
  | 67 => J.r false 0 = 1
  | 68 => J.r false 0 = 2
  | 69 => J.r false 0 = 3
  | 70 => J.r false 0 = 4
  | 71 => g J.toIndex false 0 0
  | 72 => g J.toIndex false 0 2
  | 73 => g J.toIndex false 0 3
  | 74 => g J.toIndex false 0 4
  | 75 => ph J.toIndex false 0 0
  | 76 => ph J.toIndex false 0 1
  | 77 => ph J.toIndex false 0 2
  | 78 => ph J.toIndex false 0 3
  | 79 => ph J.toIndex false 0 4
  | 80 => pure J.toIndex false 0
  | 81 => pure J.toIndex false 1
  | 82 => pure J.toIndex false 2
  | 83 => pure J.toIndex false 3
  | 84 => pure J.toIndex false 4
  | 85 => g J.toIndex true 0 0
  | 86 => g J.toIndex false 1 0
  | 87 => g J.toIndex false 2 0
  | 88 => g J.toIndex false 3 0
  | 89 => g J.toIndex false 4 0
  | 90 => g J.toIndex false 5 0
  | 91 => g J.toIndex false 6 0
  | 92 => g J.toIndex false 7 0
  | 93 => g J.toIndex true 0 1
  | 94 => g J.toIndex false 1 1
  | 95 => g J.toIndex false 2 1
  | 96 => g J.toIndex false 3 1
  | 97 => g J.toIndex false 4 1
  | 98 => g J.toIndex false 5 1
  | 99 => g J.toIndex false 6 1
  | 100 => g J.toIndex false 7 1
  | 101 => g J.toIndex true 0 2
  | 102 => g J.toIndex false 1 2
  | 103 => g J.toIndex false 2 2
  | 104 => g J.toIndex false 3 2
  | 105 => g J.toIndex false 4 2
  | 106 => g J.toIndex false 5 2
  | 107 => g J.toIndex false 6 2
  | 108 => g J.toIndex false 7 2
  | 109 => g J.toIndex true 0 3
  | 110 => g J.toIndex false 1 3
  | 111 => g J.toIndex false 2 3
  | 112 => g J.toIndex false 3 3
  | 113 => g J.toIndex false 4 3
  | 114 => g J.toIndex false 5 3
  | 115 => g J.toIndex false 6 3
  | 116 => g J.toIndex false 7 3
  | 117 => g J.toIndex true 0 4
  | 118 => g J.toIndex false 1 4
  | 119 => g J.toIndex false 2 4
  | 120 => g J.toIndex false 3 4
  | 121 => g J.toIndex false 4 4
  | 122 => g J.toIndex false 5 4
  | 123 => g J.toIndex false 6 4
  | 124 => g J.toIndex false 7 4
  | 125 => omitAt J.toIndex false 0 1 0
  | 126 => g J.toIndex true 1 0
  | 127 => g J.toIndex true 2 0
  | 128 => g J.toIndex true 3 0
  | 129 => g J.toIndex true 4 0
  | 130 => g J.toIndex true 5 0
  | 131 => g J.toIndex true 6 0
  | 132 => omitAt J.toIndex false 0 1 1
  | 133 => g J.toIndex true 1 1
  | 134 => g J.toIndex true 2 1
  | 135 => g J.toIndex true 3 1
  | 136 => g J.toIndex true 4 1
  | 137 => g J.toIndex true 5 1
  | 138 => g J.toIndex true 6 1
  | 139 => omitAt J.toIndex false 0 1 2
  | 140 => g J.toIndex true 1 2
  | 141 => g J.toIndex true 2 2
  | 142 => g J.toIndex true 3 2
  | 143 => g J.toIndex true 4 2
  | 144 => g J.toIndex true 5 2
  | 145 => g J.toIndex true 6 2
  | 146 => omitAt J.toIndex false 0 1 3
  | 147 => g J.toIndex true 1 3
  | 148 => g J.toIndex true 2 3
  | 149 => g J.toIndex true 3 3
  | 150 => g J.toIndex true 4 3
  | 151 => g J.toIndex true 5 3
  | 152 => g J.toIndex true 6 3
  | 153 => omitAt J.toIndex false 0 1 4
  | 154 => g J.toIndex true 1 4
  | 155 => g J.toIndex true 2 4
  | 156 => g J.toIndex true 3 4
  | 157 => g J.toIndex true 4 4
  | 158 => g J.toIndex true 5 4
  | 159 => g J.toIndex true 6 4
  | 160 => omitAt J.toIndex false 0 2 0
  | 161 => omitAt J.toIndex false 0 2 1
  | 162 => omitAt J.toIndex false 0 2 2
  | 163 => omitAt J.toIndex false 0 2 3
  | 164 => omitAt J.toIndex false 0 2 4
  | 165 => omitAt J.toIndex false 0 3 0
  | 166 => omitAt J.toIndex false 0 3 1
  | 167 => omitAt J.toIndex false 0 3 2
  | 168 => omitAt J.toIndex false 0 3 3
  | 169 => omitAt J.toIndex false 0 3 4
  | 170 => omitAt J.toIndex false 0 4 0
  | 171 => omitAt J.toIndex false 0 4 1
  | 172 => omitAt J.toIndex false 0 4 2
  | 173 => omitAt J.toIndex false 0 4 3
  | 174 => omitAt J.toIndex false 0 4 4
  | 175 => omitAt J.toIndex false 0 5 0
  | 176 => omitAt J.toIndex false 0 5 1
  | 177 => omitAt J.toIndex false 0 5 2
  | 178 => omitAt J.toIndex false 0 5 3
  | 179 => omitAt J.toIndex false 0 5 4
  | 180 => omitAt J.toIndex false 0 6 0
  | 181 => omitAt J.toIndex false 0 6 1
  | 182 => omitAt J.toIndex false 0 6 2
  | 183 => omitAt J.toIndex false 0 6 3
  | 184 => omitAt J.toIndex false 0 6 4
  | 185 => omitAt J.toIndex false 0 7 0
  | 186 => omitAt J.toIndex false 0 7 1
  | 187 => omitAt J.toIndex false 0 7 2
  | 188 => omitAt J.toIndex false 0 7 3
  | 189 => omitAt J.toIndex false 0 7 4
  | 190 => J.r false 1 = 0
  | 191 => J.r false 1 = 1
  | 192 => J.r false 1 = 2
  | 193 => J.r false 1 = 3
  | 194 => J.r false 1 = 4
  | 195 => ph J.toIndex false 1 0
  | 196 => ph J.toIndex false 1 1
  | 197 => ph J.toIndex false 1 2
  | 198 => ph J.toIndex false 1 3
  | 199 => ph J.toIndex false 1 4
  | 200 => omitAt J.toIndex false 1 0 0
  | 201 => omitAt J.toIndex false 1 0 1
  | 202 => omitAt J.toIndex false 1 0 2
  | 203 => omitAt J.toIndex false 1 0 3
  | 204 => omitAt J.toIndex false 1 0 4
  | 205 => omitAt J.toIndex false 1 2 0
  | 206 => omitAt J.toIndex false 1 2 1
  | 207 => omitAt J.toIndex false 1 2 2
  | 208 => omitAt J.toIndex false 1 2 3
  | 209 => omitAt J.toIndex false 1 2 4
  | 210 => omitAt J.toIndex false 1 3 0
  | 211 => omitAt J.toIndex false 1 3 1
  | 212 => omitAt J.toIndex false 1 3 2
  | 213 => omitAt J.toIndex false 1 3 3
  | 214 => omitAt J.toIndex false 1 3 4
  | 215 => omitAt J.toIndex false 1 4 0
  | 216 => omitAt J.toIndex false 1 4 1
  | 217 => omitAt J.toIndex false 1 4 2
  | 218 => omitAt J.toIndex false 1 4 3
  | 219 => omitAt J.toIndex false 1 4 4
  | 220 => omitAt J.toIndex false 1 5 0
  | 221 => omitAt J.toIndex false 1 5 1
  | 222 => omitAt J.toIndex false 1 5 2
  | 223 => omitAt J.toIndex false 1 5 3
  | 224 => omitAt J.toIndex false 1 5 4
  | 225 => omitAt J.toIndex false 1 6 0
  | 226 => omitAt J.toIndex false 1 6 1
  | 227 => omitAt J.toIndex false 1 6 2
  | 228 => omitAt J.toIndex false 1 6 3
  | 229 => omitAt J.toIndex false 1 6 4
  | 230 => omitAt J.toIndex false 1 7 0
  | 231 => omitAt J.toIndex false 1 7 1
  | 232 => omitAt J.toIndex false 1 7 2
  | 233 => omitAt J.toIndex false 1 7 3
  | 234 => omitAt J.toIndex false 1 7 4
  | 235 => J.r false 2 = 0
  | 236 => J.r false 2 = 1
  | 237 => J.r false 2 = 2
  | 238 => J.r false 2 = 3
  | 239 => J.r false 2 = 4
  | 240 => ph J.toIndex false 2 0
  | 241 => ph J.toIndex false 2 1
  | 242 => ph J.toIndex false 2 2
  | 243 => ph J.toIndex false 2 3
  | 244 => ph J.toIndex false 2 4
  | 245 => omitAt J.toIndex false 2 0 0
  | 246 => omitAt J.toIndex false 2 0 1
  | 247 => omitAt J.toIndex false 2 0 2
  | 248 => omitAt J.toIndex false 2 0 3
  | 249 => omitAt J.toIndex false 2 0 4
  | 250 => omitAt J.toIndex false 2 1 0
  | 251 => omitAt J.toIndex false 2 1 1
  | 252 => omitAt J.toIndex false 2 1 2
  | 253 => omitAt J.toIndex false 2 1 3
  | 254 => omitAt J.toIndex false 2 1 4
  | 255 => omitAt J.toIndex false 2 3 0
  | 256 => omitAt J.toIndex false 2 3 1
  | 257 => omitAt J.toIndex false 2 3 2
  | 258 => omitAt J.toIndex false 2 3 3
  | 259 => omitAt J.toIndex false 2 3 4
  | 260 => omitAt J.toIndex false 2 4 0
  | 261 => omitAt J.toIndex false 2 4 1
  | 262 => omitAt J.toIndex false 2 4 2
  | 263 => omitAt J.toIndex false 2 4 3
  | 264 => omitAt J.toIndex false 2 4 4
  | 265 => omitAt J.toIndex false 2 5 0
  | 266 => omitAt J.toIndex false 2 5 1
  | 267 => omitAt J.toIndex false 2 5 2
  | 268 => omitAt J.toIndex false 2 5 3
  | 269 => omitAt J.toIndex false 2 5 4
  | 270 => omitAt J.toIndex false 2 6 0
  | 271 => omitAt J.toIndex false 2 6 1
  | 272 => omitAt J.toIndex false 2 6 2
  | 273 => omitAt J.toIndex false 2 6 3
  | 274 => omitAt J.toIndex false 2 6 4
  | 275 => omitAt J.toIndex false 2 7 0
  | 276 => omitAt J.toIndex false 2 7 1
  | 277 => omitAt J.toIndex false 2 7 2
  | 278 => omitAt J.toIndex false 2 7 3
  | 279 => omitAt J.toIndex false 2 7 4
  | 280 => J.r false 3 = 0
  | 281 => J.r false 3 = 1
  | 282 => J.r false 3 = 2
  | 283 => J.r false 3 = 3
  | 284 => J.r false 3 = 4
  | 285 => ph J.toIndex false 3 0
  | 286 => ph J.toIndex false 3 1
  | 287 => ph J.toIndex false 3 2
  | 288 => ph J.toIndex false 3 3
  | 289 => ph J.toIndex false 3 4
  | 290 => omitAt J.toIndex false 3 0 0
  | 291 => omitAt J.toIndex false 3 0 1
  | 292 => omitAt J.toIndex false 3 0 2
  | 293 => omitAt J.toIndex false 3 0 3
  | 294 => omitAt J.toIndex false 3 0 4
  | 295 => omitAt J.toIndex false 3 1 0
  | 296 => omitAt J.toIndex false 3 1 1
  | 297 => omitAt J.toIndex false 3 1 2
  | 298 => omitAt J.toIndex false 3 1 3
  | 299 => omitAt J.toIndex false 3 1 4
  | 300 => omitAt J.toIndex false 3 2 0
  | 301 => omitAt J.toIndex false 3 2 1
  | 302 => omitAt J.toIndex false 3 2 2
  | 303 => omitAt J.toIndex false 3 2 3
  | 304 => omitAt J.toIndex false 3 2 4
  | 305 => omitAt J.toIndex false 3 4 0
  | 306 => omitAt J.toIndex false 3 4 1
  | 307 => omitAt J.toIndex false 3 4 2
  | 308 => omitAt J.toIndex false 3 4 3
  | 309 => omitAt J.toIndex false 3 4 4
  | 310 => omitAt J.toIndex false 3 5 0
  | 311 => omitAt J.toIndex false 3 5 1
  | 312 => omitAt J.toIndex false 3 5 2
  | 313 => omitAt J.toIndex false 3 5 3
  | 314 => omitAt J.toIndex false 3 5 4
  | 315 => omitAt J.toIndex false 3 6 0
  | 316 => omitAt J.toIndex false 3 6 1
  | 317 => omitAt J.toIndex false 3 6 2
  | 318 => omitAt J.toIndex false 3 6 3
  | 319 => omitAt J.toIndex false 3 6 4
  | 320 => omitAt J.toIndex false 3 7 0
  | 321 => omitAt J.toIndex false 3 7 1
  | 322 => omitAt J.toIndex false 3 7 2
  | 323 => omitAt J.toIndex false 3 7 3
  | 324 => omitAt J.toIndex false 3 7 4
  | 325 => J.r false 4 = 0
  | 326 => J.r false 4 = 1
  | 327 => J.r false 4 = 2
  | 328 => J.r false 4 = 3
  | 329 => J.r false 4 = 4
  | 330 => ph J.toIndex false 4 0
  | 331 => ph J.toIndex false 4 1
  | 332 => ph J.toIndex false 4 2
  | 333 => ph J.toIndex false 4 3
  | 334 => ph J.toIndex false 4 4
  | 335 => omitAt J.toIndex false 4 0 0
  | 336 => omitAt J.toIndex false 4 0 1
  | 337 => omitAt J.toIndex false 4 0 2
  | 338 => omitAt J.toIndex false 4 0 3
  | 339 => omitAt J.toIndex false 4 0 4
  | 340 => omitAt J.toIndex false 4 1 0
  | 341 => omitAt J.toIndex false 4 1 1
  | 342 => omitAt J.toIndex false 4 1 2
  | 343 => omitAt J.toIndex false 4 1 3
  | 344 => omitAt J.toIndex false 4 1 4
  | 345 => omitAt J.toIndex false 4 2 0
  | 346 => omitAt J.toIndex false 4 2 1
  | 347 => omitAt J.toIndex false 4 2 2
  | 348 => omitAt J.toIndex false 4 2 3
  | 349 => omitAt J.toIndex false 4 2 4
  | 350 => omitAt J.toIndex false 4 3 0
  | 351 => omitAt J.toIndex false 4 3 1
  | 352 => omitAt J.toIndex false 4 3 2
  | 353 => omitAt J.toIndex false 4 3 3
  | 354 => omitAt J.toIndex false 4 3 4
  | 355 => omitAt J.toIndex false 4 5 0
  | 356 => omitAt J.toIndex false 4 5 1
  | 357 => omitAt J.toIndex false 4 5 2
  | 358 => omitAt J.toIndex false 4 5 3
  | 359 => omitAt J.toIndex false 4 5 4
  | 360 => omitAt J.toIndex false 4 6 0
  | 361 => omitAt J.toIndex false 4 6 1
  | 362 => omitAt J.toIndex false 4 6 2
  | 363 => omitAt J.toIndex false 4 6 3
  | 364 => omitAt J.toIndex false 4 6 4
  | 365 => omitAt J.toIndex false 4 7 0
  | 366 => omitAt J.toIndex false 4 7 1
  | 367 => omitAt J.toIndex false 4 7 2
  | 368 => omitAt J.toIndex false 4 7 3
  | 369 => omitAt J.toIndex false 4 7 4
  | 370 => J.r false 5 = 0
  | 371 => J.r false 5 = 1
  | 372 => J.r false 5 = 2
  | 373 => J.r false 5 = 3
  | 374 => J.r false 5 = 4
  | 375 => ph J.toIndex false 5 0
  | 376 => ph J.toIndex false 5 1
  | 377 => ph J.toIndex false 5 2
  | 378 => ph J.toIndex false 5 3
  | 379 => ph J.toIndex false 5 4
  | 380 => omitAt J.toIndex false 5 0 0
  | 381 => omitAt J.toIndex false 5 0 1
  | 382 => omitAt J.toIndex false 5 0 2
  | 383 => omitAt J.toIndex false 5 0 3
  | 384 => omitAt J.toIndex false 5 0 4
  | 385 => omitAt J.toIndex false 5 1 0
  | 386 => omitAt J.toIndex false 5 1 1
  | 387 => omitAt J.toIndex false 5 1 2
  | 388 => omitAt J.toIndex false 5 1 3
  | 389 => omitAt J.toIndex false 5 1 4
  | 390 => omitAt J.toIndex false 5 2 0
  | 391 => omitAt J.toIndex false 5 2 1
  | 392 => omitAt J.toIndex false 5 2 2
  | 393 => omitAt J.toIndex false 5 2 3
  | 394 => omitAt J.toIndex false 5 2 4
  | 395 => omitAt J.toIndex false 5 3 0
  | 396 => omitAt J.toIndex false 5 3 1
  | 397 => omitAt J.toIndex false 5 3 2
  | 398 => omitAt J.toIndex false 5 3 3
  | 399 => omitAt J.toIndex false 5 3 4
  | 400 => omitAt J.toIndex false 5 4 0
  | 401 => omitAt J.toIndex false 5 4 1
  | 402 => omitAt J.toIndex false 5 4 2
  | 403 => omitAt J.toIndex false 5 4 3
  | 404 => omitAt J.toIndex false 5 4 4
  | 405 => omitAt J.toIndex false 5 6 0
  | 406 => omitAt J.toIndex false 5 6 1
  | 407 => omitAt J.toIndex false 5 6 2
  | 408 => omitAt J.toIndex false 5 6 3
  | 409 => omitAt J.toIndex false 5 6 4
  | 410 => omitAt J.toIndex false 5 7 0
  | 411 => omitAt J.toIndex false 5 7 1
  | 412 => omitAt J.toIndex false 5 7 2
  | 413 => omitAt J.toIndex false 5 7 3
  | 414 => omitAt J.toIndex false 5 7 4
  | 415 => J.r false 6 = 0
  | 416 => J.r false 6 = 1
  | 417 => J.r false 6 = 2
  | 418 => J.r false 6 = 3
  | 419 => J.r false 6 = 4
  | 420 => ph J.toIndex false 6 0
  | 421 => ph J.toIndex false 6 1
  | 422 => ph J.toIndex false 6 2
  | 423 => ph J.toIndex false 6 3
  | 424 => ph J.toIndex false 6 4
  | 425 => omitAt J.toIndex false 6 0 0
  | 426 => omitAt J.toIndex false 6 0 1
  | 427 => omitAt J.toIndex false 6 0 2
  | 428 => omitAt J.toIndex false 6 0 3
  | 429 => omitAt J.toIndex false 6 0 4
  | 430 => omitAt J.toIndex false 6 1 0
  | 431 => omitAt J.toIndex false 6 1 1
  | 432 => omitAt J.toIndex false 6 1 2
  | 433 => omitAt J.toIndex false 6 1 3
  | 434 => omitAt J.toIndex false 6 1 4
  | 435 => omitAt J.toIndex false 6 2 0
  | 436 => omitAt J.toIndex false 6 2 1
  | 437 => omitAt J.toIndex false 6 2 2
  | 438 => omitAt J.toIndex false 6 2 3
  | 439 => omitAt J.toIndex false 6 2 4
  | 440 => omitAt J.toIndex false 6 3 0
  | 441 => omitAt J.toIndex false 6 3 1
  | 442 => omitAt J.toIndex false 6 3 2
  | 443 => omitAt J.toIndex false 6 3 3
  | 444 => omitAt J.toIndex false 6 3 4
  | 445 => omitAt J.toIndex false 6 4 0
  | 446 => omitAt J.toIndex false 6 4 1
  | 447 => omitAt J.toIndex false 6 4 2
  | 448 => omitAt J.toIndex false 6 4 3
  | 449 => omitAt J.toIndex false 6 4 4
  | 450 => omitAt J.toIndex false 6 5 0
  | 451 => omitAt J.toIndex false 6 5 1
  | 452 => omitAt J.toIndex false 6 5 2
  | 453 => omitAt J.toIndex false 6 5 3
  | 454 => omitAt J.toIndex false 6 5 4
  | 455 => omitAt J.toIndex false 6 7 0
  | 456 => omitAt J.toIndex false 6 7 1
  | 457 => omitAt J.toIndex false 6 7 2
  | 458 => omitAt J.toIndex false 6 7 3
  | 459 => omitAt J.toIndex false 6 7 4
  | 460 => J.r false 7 = 0
  | 461 => J.r false 7 = 1
  | 462 => J.r false 7 = 2
  | 463 => J.r false 7 = 3
  | 464 => J.r false 7 = 4
  | 465 => ph J.toIndex false 7 0
  | 466 => ph J.toIndex false 7 1
  | 467 => ph J.toIndex false 7 2
  | 468 => ph J.toIndex false 7 3
  | 469 => ph J.toIndex false 7 4
  | 475 => g J.toIndex true 0 5
  | 481 => g J.toIndex true 1 5
  | 487 => g J.toIndex true 2 5
  | 493 => g J.toIndex true 3 5
  | 499 => g J.toIndex true 4 5
  | 505 => g J.toIndex true 5 5
  | 511 => g J.toIndex true 6 5
  | 512 => own J.toIndex false 7 0
  | 513 => omitAt J.toIndex false 7 0 0
  | 514 => omitAt J.toIndex false 7 0 1
  | 515 => omitAt J.toIndex false 7 0 2
  | 516 => omitAt J.toIndex false 7 0 3
  | 517 => omitAt J.toIndex false 7 0 4
  | 518 => own J.toIndex false 7 1
  | 519 => omitAt J.toIndex false 7 1 0
  | 520 => omitAt J.toIndex false 7 1 1
  | 521 => omitAt J.toIndex false 7 1 2
  | 522 => omitAt J.toIndex false 7 1 3
  | 523 => omitAt J.toIndex false 7 1 4
  | 524 => own J.toIndex false 7 2
  | 525 => omitAt J.toIndex false 7 2 0
  | 526 => omitAt J.toIndex false 7 2 1
  | 527 => omitAt J.toIndex false 7 2 2
  | 528 => omitAt J.toIndex false 7 2 3
  | 529 => omitAt J.toIndex false 7 2 4
  | 530 => own J.toIndex false 7 3
  | 531 => omitAt J.toIndex false 7 3 0
  | 532 => omitAt J.toIndex false 7 3 1
  | 533 => omitAt J.toIndex false 7 3 2
  | 534 => omitAt J.toIndex false 7 3 3
  | 535 => omitAt J.toIndex false 7 3 4
  | 536 => own J.toIndex false 7 4
  | 537 => omitAt J.toIndex false 7 4 0
  | 538 => omitAt J.toIndex false 7 4 1
  | 539 => omitAt J.toIndex false 7 4 2
  | 540 => omitAt J.toIndex false 7 4 3
  | 541 => omitAt J.toIndex false 7 4 4
  | 542 => own J.toIndex false 7 5
  | 543 => omitAt J.toIndex false 7 5 0
  | 544 => omitAt J.toIndex false 7 5 1
  | 545 => omitAt J.toIndex false 7 5 2
  | 546 => omitAt J.toIndex false 7 5 3
  | 547 => omitAt J.toIndex false 7 5 4
  | 548 => own J.toIndex false 7 6
  | 549 => omitAt J.toIndex false 7 6 0
  | 550 => omitAt J.toIndex false 7 6 1
  | 551 => omitAt J.toIndex false 7 6 2
  | 552 => omitAt J.toIndex false 7 6 3
  | 553 => omitAt J.toIndex false 7 6 4
  | 554 => J.r true 0 = 0
  | 555 => J.r true 0 = 1
  | 556 => J.r true 0 = 2
  | 557 => J.r true 0 = 3
  | 558 => J.r true 0 = 4
  | 559 => J.r true 0 = 5
  | 560 => ph J.toIndex true 0 0
  | 561 => ph J.toIndex true 0 1
  | 562 => ph J.toIndex true 0 2
  | 563 => ph J.toIndex true 0 3
  | 564 => ph J.toIndex true 0 4
  | 565 => pure J.toIndex true 0
  | 566 => pure J.toIndex true 1
  | 567 => pure J.toIndex true 2
  | 568 => pure J.toIndex true 3
  | 569 => pure J.toIndex true 4
  | 570 => omitAt J.toIndex true 0 1 0
  | 571 => omitAt J.toIndex true 0 1 1
  | 572 => omitAt J.toIndex true 0 1 2
  | 573 => omitAt J.toIndex true 0 1 3
  | 574 => omitAt J.toIndex true 0 1 4
  | 575 => omitAt J.toIndex true 0 1 5
  | 576 => omitAt J.toIndex true 0 2 0
  | 577 => omitAt J.toIndex true 0 2 1
  | 578 => omitAt J.toIndex true 0 2 2
  | 579 => omitAt J.toIndex true 0 2 3
  | 580 => omitAt J.toIndex true 0 2 4
  | 581 => omitAt J.toIndex true 0 2 5
  | 582 => omitAt J.toIndex true 0 3 0
  | 583 => omitAt J.toIndex true 0 3 1
  | 584 => omitAt J.toIndex true 0 3 2
  | 585 => omitAt J.toIndex true 0 3 3
  | 586 => omitAt J.toIndex true 0 3 4
  | 587 => omitAt J.toIndex true 0 3 5
  | 588 => omitAt J.toIndex true 0 4 0
  | 589 => omitAt J.toIndex true 0 4 1
  | 590 => omitAt J.toIndex true 0 4 2
  | 591 => omitAt J.toIndex true 0 4 3
  | 592 => omitAt J.toIndex true 0 4 4
  | 593 => omitAt J.toIndex true 0 4 5
  | 594 => omitAt J.toIndex true 0 5 0
  | 595 => omitAt J.toIndex true 0 5 1
  | 596 => omitAt J.toIndex true 0 5 2
  | 597 => omitAt J.toIndex true 0 5 3
  | 598 => omitAt J.toIndex true 0 5 4
  | 599 => omitAt J.toIndex true 0 5 5
  | 600 => omitAt J.toIndex true 0 6 0
  | 601 => omitAt J.toIndex true 0 6 1
  | 602 => omitAt J.toIndex true 0 6 2
  | 603 => omitAt J.toIndex true 0 6 3
  | 604 => omitAt J.toIndex true 0 6 4
  | 605 => omitAt J.toIndex true 0 6 5
  | 606 => J.r true 1 = 0
  | 607 => J.r true 1 = 1
  | 608 => J.r true 1 = 2
  | 609 => J.r true 1 = 3
  | 610 => J.r true 1 = 4
  | 611 => J.r true 1 = 5
  | 612 => ph J.toIndex true 1 0
  | 613 => ph J.toIndex true 1 1
  | 614 => ph J.toIndex true 1 2
  | 615 => ph J.toIndex true 1 3
  | 616 => ph J.toIndex true 1 4
  | 617 => omitAt J.toIndex true 1 0 0
  | 618 => omitAt J.toIndex true 1 0 1
  | 619 => omitAt J.toIndex true 1 0 2
  | 620 => omitAt J.toIndex true 1 0 3
  | 621 => omitAt J.toIndex true 1 0 4
  | 622 => omitAt J.toIndex true 1 0 5
  | 623 => omitAt J.toIndex true 1 2 0
  | 624 => omitAt J.toIndex true 1 2 1
  | 625 => omitAt J.toIndex true 1 2 2
  | 626 => omitAt J.toIndex true 1 2 3
  | 627 => omitAt J.toIndex true 1 2 4
  | 628 => omitAt J.toIndex true 1 2 5
  | 629 => omitAt J.toIndex true 1 3 0
  | 630 => omitAt J.toIndex true 1 3 1
  | 631 => omitAt J.toIndex true 1 3 2
  | 632 => omitAt J.toIndex true 1 3 3
  | 633 => omitAt J.toIndex true 1 3 4
  | 634 => omitAt J.toIndex true 1 3 5
  | 635 => omitAt J.toIndex true 1 4 0
  | 636 => omitAt J.toIndex true 1 4 1
  | 637 => omitAt J.toIndex true 1 4 2
  | 638 => omitAt J.toIndex true 1 4 3
  | 639 => omitAt J.toIndex true 1 4 4
  | 640 => omitAt J.toIndex true 1 4 5
  | 641 => omitAt J.toIndex true 1 5 0
  | 642 => omitAt J.toIndex true 1 5 1
  | 643 => omitAt J.toIndex true 1 5 2
  | 644 => omitAt J.toIndex true 1 5 3
  | 645 => omitAt J.toIndex true 1 5 4
  | 646 => omitAt J.toIndex true 1 5 5
  | 647 => omitAt J.toIndex true 1 6 0
  | 648 => omitAt J.toIndex true 1 6 1
  | 649 => omitAt J.toIndex true 1 6 2
  | 650 => omitAt J.toIndex true 1 6 3
  | 651 => omitAt J.toIndex true 1 6 4
  | 652 => omitAt J.toIndex true 1 6 5
  | 653 => J.r true 2 = 0
  | 654 => J.r true 2 = 1
  | 655 => J.r true 2 = 2
  | 656 => J.r true 2 = 3
  | 657 => J.r true 2 = 4
  | 658 => J.r true 2 = 5
  | 659 => ph J.toIndex true 2 0
  | 660 => ph J.toIndex true 2 1
  | 661 => ph J.toIndex true 2 2
  | 662 => ph J.toIndex true 2 3
  | 663 => ph J.toIndex true 2 4
  | 664 => omitAt J.toIndex true 2 0 0
  | 665 => omitAt J.toIndex true 2 0 1
  | 666 => omitAt J.toIndex true 2 0 2
  | 667 => omitAt J.toIndex true 2 0 3
  | 668 => omitAt J.toIndex true 2 0 4
  | 669 => omitAt J.toIndex true 2 0 5
  | 670 => omitAt J.toIndex true 2 1 0
  | 671 => omitAt J.toIndex true 2 1 1
  | 672 => omitAt J.toIndex true 2 1 2
  | 673 => omitAt J.toIndex true 2 1 3
  | 674 => omitAt J.toIndex true 2 1 4
  | 675 => omitAt J.toIndex true 2 1 5
  | 676 => omitAt J.toIndex true 2 3 0
  | 677 => omitAt J.toIndex true 2 3 1
  | 678 => omitAt J.toIndex true 2 3 2
  | 679 => omitAt J.toIndex true 2 3 3
  | 680 => omitAt J.toIndex true 2 3 4
  | 681 => omitAt J.toIndex true 2 3 5
  | 682 => omitAt J.toIndex true 2 4 0
  | 683 => omitAt J.toIndex true 2 4 1
  | 684 => omitAt J.toIndex true 2 4 2
  | 685 => omitAt J.toIndex true 2 4 3
  | 686 => omitAt J.toIndex true 2 4 4
  | 687 => omitAt J.toIndex true 2 4 5
  | 688 => omitAt J.toIndex true 2 5 0
  | 689 => omitAt J.toIndex true 2 5 1
  | 690 => omitAt J.toIndex true 2 5 2
  | 691 => omitAt J.toIndex true 2 5 3
  | 692 => omitAt J.toIndex true 2 5 4
  | 693 => omitAt J.toIndex true 2 5 5
  | 694 => omitAt J.toIndex true 2 6 0
  | 695 => omitAt J.toIndex true 2 6 1
  | 696 => omitAt J.toIndex true 2 6 2
  | 697 => omitAt J.toIndex true 2 6 3
  | 698 => omitAt J.toIndex true 2 6 4
  | 699 => omitAt J.toIndex true 2 6 5
  | 700 => J.r true 3 = 0
  | 701 => J.r true 3 = 1
  | 702 => J.r true 3 = 2
  | 703 => J.r true 3 = 3
  | 704 => J.r true 3 = 4
  | 705 => J.r true 3 = 5
  | 706 => ph J.toIndex true 3 0
  | 707 => ph J.toIndex true 3 1
  | 708 => ph J.toIndex true 3 2
  | 709 => ph J.toIndex true 3 3
  | 710 => ph J.toIndex true 3 4
  | 711 => omitAt J.toIndex true 3 0 0
  | 712 => omitAt J.toIndex true 3 0 1
  | 713 => omitAt J.toIndex true 3 0 2
  | 714 => omitAt J.toIndex true 3 0 3
  | 715 => omitAt J.toIndex true 3 0 4
  | 716 => omitAt J.toIndex true 3 0 5
  | 717 => omitAt J.toIndex true 3 1 0
  | 718 => omitAt J.toIndex true 3 1 1
  | 719 => omitAt J.toIndex true 3 1 2
  | 720 => omitAt J.toIndex true 3 1 3
  | 721 => omitAt J.toIndex true 3 1 4
  | 722 => omitAt J.toIndex true 3 1 5
  | 723 => omitAt J.toIndex true 3 2 0
  | 724 => omitAt J.toIndex true 3 2 1
  | 725 => omitAt J.toIndex true 3 2 2
  | 726 => omitAt J.toIndex true 3 2 3
  | 727 => omitAt J.toIndex true 3 2 4
  | 728 => omitAt J.toIndex true 3 2 5
  | 729 => omitAt J.toIndex true 3 4 0
  | 730 => omitAt J.toIndex true 3 4 1
  | 731 => omitAt J.toIndex true 3 4 2
  | 732 => omitAt J.toIndex true 3 4 3
  | 733 => omitAt J.toIndex true 3 4 4
  | 734 => omitAt J.toIndex true 3 4 5
  | 735 => omitAt J.toIndex true 3 5 0
  | 736 => omitAt J.toIndex true 3 5 1
  | 737 => omitAt J.toIndex true 3 5 2
  | 738 => omitAt J.toIndex true 3 5 3
  | 739 => omitAt J.toIndex true 3 5 4
  | 740 => omitAt J.toIndex true 3 5 5
  | 741 => omitAt J.toIndex true 3 6 0
  | 742 => omitAt J.toIndex true 3 6 1
  | 743 => omitAt J.toIndex true 3 6 2
  | 744 => omitAt J.toIndex true 3 6 3
  | 745 => omitAt J.toIndex true 3 6 4
  | 746 => omitAt J.toIndex true 3 6 5
  | 747 => J.r true 4 = 0
  | 748 => J.r true 4 = 1
  | 749 => J.r true 4 = 2
  | 750 => J.r true 4 = 3
  | 751 => J.r true 4 = 4
  | 752 => J.r true 4 = 5
  | 753 => ph J.toIndex true 4 0
  | 754 => ph J.toIndex true 4 1
  | 755 => ph J.toIndex true 4 2
  | 756 => ph J.toIndex true 4 3
  | 757 => ph J.toIndex true 4 4
  | 758 => omitAt J.toIndex true 4 0 0
  | 759 => omitAt J.toIndex true 4 0 1
  | 760 => omitAt J.toIndex true 4 0 2
  | 761 => omitAt J.toIndex true 4 0 3
  | 762 => omitAt J.toIndex true 4 0 4
  | 763 => omitAt J.toIndex true 4 0 5
  | 764 => omitAt J.toIndex true 4 1 0
  | 765 => omitAt J.toIndex true 4 1 1
  | 766 => omitAt J.toIndex true 4 1 2
  | 767 => omitAt J.toIndex true 4 1 3
  | 768 => omitAt J.toIndex true 4 1 4
  | 769 => omitAt J.toIndex true 4 1 5
  | 770 => omitAt J.toIndex true 4 2 0
  | 771 => omitAt J.toIndex true 4 2 1
  | 772 => omitAt J.toIndex true 4 2 2
  | 773 => omitAt J.toIndex true 4 2 3
  | 774 => omitAt J.toIndex true 4 2 4
  | 775 => omitAt J.toIndex true 4 2 5
  | 776 => omitAt J.toIndex true 4 3 0
  | 777 => omitAt J.toIndex true 4 3 1
  | 778 => omitAt J.toIndex true 4 3 2
  | 779 => omitAt J.toIndex true 4 3 3
  | 780 => omitAt J.toIndex true 4 3 4
  | 781 => omitAt J.toIndex true 4 3 5
  | 782 => omitAt J.toIndex true 4 5 0
  | 783 => omitAt J.toIndex true 4 5 1
  | 784 => omitAt J.toIndex true 4 5 2
  | 785 => omitAt J.toIndex true 4 5 3
  | 786 => omitAt J.toIndex true 4 5 4
  | 787 => omitAt J.toIndex true 4 5 5
  | 788 => omitAt J.toIndex true 4 6 0
  | 789 => omitAt J.toIndex true 4 6 1
  | 790 => omitAt J.toIndex true 4 6 2
  | 791 => omitAt J.toIndex true 4 6 3
  | 792 => omitAt J.toIndex true 4 6 4
  | 793 => omitAt J.toIndex true 4 6 5
  | 794 => J.r true 5 = 0
  | 795 => J.r true 5 = 1
  | 796 => J.r true 5 = 2
  | 797 => J.r true 5 = 3
  | 798 => J.r true 5 = 4
  | 799 => J.r true 5 = 5
  | 800 => ph J.toIndex true 5 0
  | 801 => ph J.toIndex true 5 1
  | 802 => ph J.toIndex true 5 2
  | 803 => ph J.toIndex true 5 3
  | 804 => ph J.toIndex true 5 4
  | 805 => omitAt J.toIndex true 5 0 0
  | 806 => omitAt J.toIndex true 5 0 1
  | 807 => omitAt J.toIndex true 5 0 2
  | 808 => omitAt J.toIndex true 5 0 3
  | 809 => omitAt J.toIndex true 5 0 4
  | 810 => omitAt J.toIndex true 5 0 5
  | 811 => omitAt J.toIndex true 5 1 0
  | 812 => omitAt J.toIndex true 5 1 1
  | 813 => omitAt J.toIndex true 5 1 2
  | 814 => omitAt J.toIndex true 5 1 3
  | 815 => omitAt J.toIndex true 5 1 4
  | 816 => omitAt J.toIndex true 5 1 5
  | 817 => omitAt J.toIndex true 5 2 0
  | 818 => omitAt J.toIndex true 5 2 1
  | 819 => omitAt J.toIndex true 5 2 2
  | 820 => omitAt J.toIndex true 5 2 3
  | 821 => omitAt J.toIndex true 5 2 4
  | 822 => omitAt J.toIndex true 5 2 5
  | 823 => omitAt J.toIndex true 5 3 0
  | 824 => omitAt J.toIndex true 5 3 1
  | 825 => omitAt J.toIndex true 5 3 2
  | 826 => omitAt J.toIndex true 5 3 3
  | 827 => omitAt J.toIndex true 5 3 4
  | 828 => omitAt J.toIndex true 5 3 5
  | 829 => omitAt J.toIndex true 5 4 0
  | 830 => omitAt J.toIndex true 5 4 1
  | 831 => omitAt J.toIndex true 5 4 2
  | 832 => omitAt J.toIndex true 5 4 3
  | 833 => omitAt J.toIndex true 5 4 4
  | 834 => omitAt J.toIndex true 5 4 5
  | 835 => omitAt J.toIndex true 5 6 0
  | 836 => omitAt J.toIndex true 5 6 1
  | 837 => omitAt J.toIndex true 5 6 2
  | 838 => omitAt J.toIndex true 5 6 3
  | 839 => omitAt J.toIndex true 5 6 4
  | 840 => omitAt J.toIndex true 5 6 5
  | 841 => J.r true 6 = 0
  | 842 => J.r true 6 = 1
  | 843 => J.r true 6 = 2
  | 844 => J.r true 6 = 3
  | 845 => J.r true 6 = 4
  | 846 => J.r true 6 = 5
  | 847 => ph J.toIndex true 6 0
  | 848 => ph J.toIndex true 6 1
  | 849 => ph J.toIndex true 6 2
  | 850 => ph J.toIndex true 6 3
  | 851 => ph J.toIndex true 6 4
  | 852 => omitAt J.toIndex true 6 0 0
  | 853 => omitAt J.toIndex true 6 0 1
  | 854 => omitAt J.toIndex true 6 0 2
  | 855 => omitAt J.toIndex true 6 0 3
  | 856 => omitAt J.toIndex true 6 0 4
  | 857 => omitAt J.toIndex true 6 0 5
  | 858 => omitAt J.toIndex true 6 1 0
  | 859 => omitAt J.toIndex true 6 1 1
  | 860 => omitAt J.toIndex true 6 1 2
  | 861 => omitAt J.toIndex true 6 1 3
  | 862 => omitAt J.toIndex true 6 1 4
  | 863 => omitAt J.toIndex true 6 1 5
  | 864 => omitAt J.toIndex true 6 2 0
  | 865 => omitAt J.toIndex true 6 2 1
  | 866 => omitAt J.toIndex true 6 2 2
  | 867 => omitAt J.toIndex true 6 2 3
  | 868 => omitAt J.toIndex true 6 2 4
  | 869 => omitAt J.toIndex true 6 2 5
  | 870 => omitAt J.toIndex true 6 3 0
  | 871 => omitAt J.toIndex true 6 3 1
  | 872 => omitAt J.toIndex true 6 3 2
  | 873 => omitAt J.toIndex true 6 3 3
  | 874 => omitAt J.toIndex true 6 3 4
  | 875 => omitAt J.toIndex true 6 3 5
  | 876 => omitAt J.toIndex true 6 4 0
  | 877 => omitAt J.toIndex true 6 4 1
  | 878 => omitAt J.toIndex true 6 4 2
  | 879 => omitAt J.toIndex true 6 4 3
  | 880 => omitAt J.toIndex true 6 4 4
  | 881 => omitAt J.toIndex true 6 4 5
  | 882 => omitAt J.toIndex true 6 5 0
  | 883 => omitAt J.toIndex true 6 5 1
  | 884 => omitAt J.toIndex true 6 5 2
  | 885 => omitAt J.toIndex true 6 5 3
  | 886 => omitAt J.toIndex true 6 5 4
  | 887 => omitAt J.toIndex true 6 5 5
  | _ => False
theorem cutP {P0 : Prop} (bad : ¬ P0 → False) : P0 := by
  classical
  exact if a0 : ¬ P0 then (False.elim (bad a0)) else (let z := a0; (Classical.byContradiction (fun n => z n)))

theorem cutPPPPP {P0 P1 P2 P3 P4 : Prop} (bad : ¬ P0 → ¬ P1 → ¬ P2 → ¬ P3 → ¬ P4 → False) : P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  classical
  exact if a0 : ¬ P0 then (if a1 : ¬ P1 then (if a2 : ¬ P2 then (if a3 : ¬ P3 then (if a4 : ¬ P4 then (False.elim (bad a0 a1 a2 a3 a4)) else (let z := a4; (Or.inr (Or.inr (Or.inr (Or.inr (Classical.byContradiction (fun n => z n)))))))) else (let z := a3; (Or.inr (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))))) else (let z := a2; (Or.inr (Or.inr (Or.inl (Classical.byContradiction (fun n => z n))))))) else (let z := a1; (Or.inr (Or.inl (Classical.byContradiction (fun n => z n)))))) else (let z := a0; (Or.inl (Classical.byContradiction (fun n => z n))))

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
theorem selected {K : Candidate} {f : V → OperandId 20} {c : Bool} (J : Ordered K f c (⟨7,1,0⟩ : Shape)) (d p r) (hp : p < (⟨7,1,0⟩ : Shape).n d) (h : J.r d p = r) : loc J.toIndex d p r := h ▸ J.localizes d p hp
theorem none0 {P : Nat → Prop} (some : ∃ r, (⟨7,1,0⟩ : Shape).allowed false r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 5 ∨ (6 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none1 {P : Nat → Prop} (some : ∃ r, (⟨7,1,0⟩ : Shape).allowed true r ∧ P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) (h5 : ¬P 5) : False := by
  obtain ⟨r,ok,yes⟩ := some
  change r < 5 ∨ (5 ≤ r ∧ r < 6) at ok
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
theorem none2 {P : Nat → Prop} (some : ∃ r < 5, P r) (h0 : ¬P 0) (h1 : ¬P 1) (h2 : ¬P 2) (h3 : ¬P 3) (h4 : ¬P 4) : False := by
  obtain ⟨r,ok,yes⟩ := some
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> contradiction

end Cached8101.CP710Trace
