module split where

open import core
open import Data.Nat using (ℕ; zero; suc; _≟_; _+_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Data.List.Properties
open import Data.Nat.Properties using (+-identityʳ; +-identityˡ)

data path : (head curr : Vertex) -> (len : ℕ) -> List dart -> Set where

  nil  : (x : Vertex) -> path x x 0 []
  cons : ∀ {x y z n} {es : List dart} -> (e : Edge y z) -> path x y n es -> path x z (suc n) (mkDart e ∷ es)

data chain : ∀ {x y n rho} -> path x y n rho -> Vec Vertex (suc n) -> Set where
  self : ∀ {x} -> chain (nil x) (x ∷ [])
  suc : ∀ {x y u n rs xs} {e : Edge x y} {rho : path u x n rs} ->
    chain rho xs ->
    chain (cons e rho) (y ∷ xs)

data cycle : ∀ {n vs xs} {x : Vertex} -> (p : path x x (suc n) xs) ->
  chain p vs -> Set where
  loops : ∀ {n xs ref vs} {p : path ref ref (suc n) xs} ->
    (c : chain p vs) ->
    cycle p c

pathAppend : ∀ {x y z m n xs ys}
           → path x y m xs → path y z n ys
           → path x z (n + m) (ys Data.List.++ xs)
pathAppend p1 (nil _)     = p1
pathAppend p1 (cons e p2) = cons e (pathAppend p1 p2)


open import Data.Product using (Σ; _,_; proj₁; proj₂)

rotateDarts : ∀ {n} -> List dart -> List dart
rotateDarts []       = []
rotateDarts (d ∷ ds) = ds Data.List.++ (d ∷ [])

pathPrepend : ∀ {w x y k es}
            → (e : Edge w x) → path x y k es
            → path w y (suc k) (es Data.List.++ (mkDart e ∷ []))
pathPrepend e (nil _)     = cons e (nil _)
pathPrepend e (cons e' p) = cons e' (pathPrepend e p)

rotatePath : ∀ {x n xs} → path x x (suc n) xs
           → Σ Vertex (λ y → Σ (List dart) (λ ys → path y y (suc n) ys))
rotatePath (cons e p) = _ , _ , pathPrepend e p

data cyclicTransform {len : ℕ} : ∀ {x y xs ys} → (offset : ℕ)
  → path x x (suc len) xs → path y y (suc len) ys → Set where
  self   : ∀ {x xs} {p : path x x (suc len) xs}
         → cyclicTransform 0 p p
  rebase : ∀ {x y y' xs es m} {p : path x x (suc len) xs}
             {e : Edge y' y} {p' : path y y' len es}
         → cyclicTransform m p (cons e p')
         → cyclicTransform (suc m) p (pathPrepend e p')

-- vertices
A B C : Vertex
A = mkVertex (free 0)
B = mkVertex (free 1)
C = mkVertex (free 2)

-- edges forming a triangle
eAB : Edge A B
eAB = mkEdge A B

eBC : Edge B C
eBC = mkEdge B C

eCA : Edge C A
eCA = mkEdge C A

-- walk: A →(eAB) B →(eBC) C →(eCA) A
-- list: eCA ∷ eBC ∷ eAB ∷ []
triangle : path A A 3 (mkDart eCA ∷ mkDart eBC ∷ mkDart eAB ∷ [])
triangle = cons eCA (cons eBC (cons eAB (nil A)))

triangleChain : chain triangle (A ∷ C ∷ B ∷ A ∷ [])
triangleChain = suc (suc (suc self))

triangleCycle : cycle triangle triangleChain
triangleCycle = loops triangleChain

-- offset 0: triangle itself
step0 : cyclicTransform 0 triangle triangle
step0 = self

step1 : cyclicTransform 1 triangle (cons eBC (cons eAB (cons eCA (nil C))))
step1 = rebase {e = eCA} {p' = cons eBC (cons eAB (nil A))} self

-- q = cons eBC (cons eAB (cons eCA (nil C))), rooted at C
-- e = eBC : Edge B C, p' = cons eAB (cons eCA (nil C)) : path C B 2
step2 : cyclicTransform 2 triangle (cons eAB (cons eCA (cons eBC (nil B))))
step2 = rebase {e = eBC} {p' = cons eAB (cons eCA (nil C))} step1

-- q = cons eAB (cons eCA (cons eBC (nil B))), rooted at B
-- e = eAB : Edge A B, p' = cons eCA (cons eBC (nil B)) : path B A 2
step3 : cyclicTransform 3 triangle triangle
step3 = rebase {e = eAB} {p' = cons eCA (cons eBC (nil B))} step2

{--
data cyclicTransform {len : ℕ} : ∀ {x y xs ys} -> (offset : Fin (suc len)) ->
  path x x (suc len) xs -> path y y (suc len) ys -> Set where
  self : ∀ {p} -> cyclicTransform zero p p
  rebase : ∀ {y z k rest} {e : Edge y z} {p : path z y len rest} -> 
    cyclicTransform zero (cons e p) (pathAppend p (cons e (nil y)))
--}
{--
rotate : ∀ {n x xs ys rho first}-> (base : Vertex) ->  
  (p : path x x (suc n) (first ∷ xs)) -> {c : chain p rho} ->
  cycle p c ->
  path base base (suc n) (xs Data.List.++ (first ∷ []))
rotate = ?
--}
