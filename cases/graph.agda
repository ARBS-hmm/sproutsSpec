module graph where 

open import core
open import split
open import Data.Bool using (Bool; true; false)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat using (ℕ; zero; suc; _≟_; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-identityˡ)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Fin using (Fin; zero; suc; inject₁)
open import Data.Vec using (Vec; []; _∷_; _++_; map; init)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;subst;cong)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Nullary.Negation using (¬_)

-- ─────────────────────────────────────────────────────────────
-- Vertices v0 … v7
-- ─────────────────────────────────────────────────────────────
v0 v1 v2 v3 v4 v5 v6 v7 : Vertex
v0 = mkVertex (free 0)
v1 = mkVertex (free 1)
v2 = mkVertex (free 2)
v3 = mkVertex (free 3)
v4 = mkVertex (free 4)
v5 = mkVertex (free 5)
v6 = mkVertex (free 6)
v7 = mkVertex (free 7)

-- ─────────────────────────────────────────────────────────────
-- Undirected edges (one orientation each)
--
-- adjacency:
--   0 : [1]
--   1 : [0,2,7]
--   2 : [1,3,4]
--   3 : [2,4]
--   4 : [2,3,5]
--   5 : [7,4,6]
--   6 : [5]
--   7 : [1,5]
-- ─────────────────────────────────────────────────────────────

e01 : Edge v0 v1
e01 = mkEdge v0 v1

e12 : Edge v1 v2
e12 = mkEdge v1 v2

e17 : Edge v1 v7
e17 = mkEdge v1 v7

e23 : Edge v2 v3
e23 = mkEdge v2 v3

e24 : Edge v2 v4
e24 = mkEdge v2 v4

e34 : Edge v3 v4
e34 = mkEdge v3 v4

e45 : Edge v4 v5
e45 = mkEdge v4 v5

e57 : Edge v5 v7
e57 = mkEdge v5 v7

e56 : Edge v5 v6
e56 = mkEdge v5 v6

-- ─────────────────────────────────────────────────────────────
-- Darts
--
-- dXY = X → Y
-- dYX = Y → X
-- ─────────────────────────────────────────────────────────────

d01 d10 d12 d21 d17 d71 d23 d32 d24 d42
  d34 d43 d45 d54 d57 d75 d56 d65 : dart

d01 = mkDart e01
d10 = mkDart (inv e01)

d12 = mkDart e12
d21 = mkDart (inv e12)

d17 = mkDart e17
d71 = mkDart (inv e17)

d23 = mkDart e23
d32 = mkDart (inv e23)

d24 = mkDart e24
d42 = mkDart (inv e24)

d34 = mkDart e34
d43 = mkDart (inv e34)

d45 = mkDart e45
d54 = mkDart (inv e45)

d57 = mkDart e57
d75 = mkDart (inv e57)

d56 = mkDart e56
d65 = mkDart (inv e56)

-- ─────────────────────────────────────────────────────────────
-- Local rotations
--
-- The order is exactly the order of the adjacency lists.
--
-- Each rotation contains OUTGOING darts from its vertex.
-- ─────────────────────────────────────────────────────────────

-- v0 : [v1]
rot0 : Rot v0
rot0 = r1 e01 {atomD}

-- v1 : [v0,v2,v7]
rot1 : Rot v1
rot1 = r3 (inv e01) e12 e17
          {dualD} {atomD} {atomD}

-- v2 : [v1,v3,v4]
rot2 : Rot v2
rot2 = r3 (inv e12) e23 e24
          {dualD} {atomD} {atomD}

-- v3 : [v2,v4]
rot3 : Rot v3
rot3 = r2 (inv e23) e34
          {dualD} {atomD}

-- v4 : [v2,v3,v5]
rot4 : Rot v4
rot4 = r3 (inv e24) (inv e34) e45
          {dualD} {dualD} {atomD}

-- v5 : [v7,v4,v6]
rot5 : Rot v5
rot5 = r3 (e57) (inv e45) e56
          {atomD} {dualD} {atomD}

-- v6 : [v5]
rot6 : Rot v6
rot6 = r1 (inv e56) {dualD}

-- v7 : [v1,v5]
rot7 : Rot v7
rot7 = r2 (inv e17) (inv e57)
          {dualD} {dualD}

-- ─────────────────────────────────────────────────────────────
-- Rotation system
-- ─────────────────────────────────────────────────────────────

graphRot : rotMap 8
graphRot =
  cons v0 rot0
  (cons v1 rot1
  (cons v2 rot2
  (cons v3 rot3
  (cons v4 rot4
  (cons v5 rot5
  (cons v6 rot6
  (cons v7 rot7
  nil)))))))

{--del24 : path v2 v2 4
  (mkDart e23 ∷ mkDart e34 ∷ mkDart (inv e24) ∷ [])
del24 =
  cons e23
    (cons e34
      (cons (inv e24)
        (nil v2)))

cycle24 = cyclic graphRot d24 

idk : proj₂ (proj₂ cycle24) ≡ del24
idk = refl
--}
--

lencheck : proj₁ (cyclic graphRot d23) ≡ 10
lencheck = refl

cycle32 : path v3 v3 3 _
cycle32 = proj₂ (proj₂ (cyclic graphRot d32))

del' : path v3 v3 3 (mkDart (inv e23) ∷ mkDart e24 ∷ mkDart (inv e34) ∷ [])
del' = cons (inv e23) (cons e24 (cons (inv e34) (nil v3)))

idk : cycle32 ≡ del'
idk = refl

len24 : proj₁ (cyclic graphRot d24) ≡ 3
len24 = refl

len17 : proj₁ (cyclic graphRot d17) ≡ 5
len17 = refl

{--
triangle : path A A 3
  (mkDart eAB ∷ mkDart eBC ∷ mkDart eCA ∷ [])
triangle =
  cons eAB
    (cons eBC
      (cons eCA
        (nil A)))

triangleChain : chain triangle (A ∷ B ∷ C ∷ A ∷ [])
triangleChain = suc (suc (suc self))

triangleCycle : cycle triangle triangleChain
triangleCycle = loops triangleChain

path1 : path B B 3 (mkDart eBC ∷ mkDart eCA ∷ mkDart eAB ∷ [])
path1 = cons eBC (cons eCA (cons eAB (nil B)))

chain1 : chain path1 (B ∷ C ∷ A ∷ B ∷ [])
chain1 = suc (suc (suc self))

path2 : path C C 3 (mkDart eCA ∷ mkDart eAB ∷ mkDart eBC ∷ [])
path2 = cons eCA (cons eAB (cons eBC (nil C)))

chain2 : chain path2 (C ∷ A ∷ B ∷ C ∷ [])
chain2 = suc (suc (suc self))

-- rotations, now chain-indexed
step0 : cyclicTransform zero triangleChain triangleChain
step0 = self

step1 : cyclicTransform (suc zero) triangleChain chain1
step1 = rebase  self

step2 : cyclicTransform (suc (suc zero)) triangleChain chain2
step2 = rebase step1

c2 : cyclicTransform (suc zero) chain2 triangleChain
c2 = rebase self
--}
