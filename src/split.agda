module split where

open import core
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Bool using (Bool; true; false)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Bool using (Bool;true;false)
open import Data.Nat using (ℕ; zero; suc; _≟_; _+_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Data.List.Properties
open import Data.Nat.Properties using (+-identityʳ; +-identityˡ)
open import Data.Fin using (Fin; zero; suc; inject₁)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Data.Product using (_×_; _,_; proj₁; proj₂)


data path : (head curr : Vertex) -> (len : ℕ) -> Vec dart len -> Set where
  nil  : (x : Vertex) -> path x x 0 []
  cons : ∀ {x y z n} {es : Vec dart n} -> 
    (e : Edge x y) -> path y z n es -> 
    path x z (suc n) (mkDart e ∷ es)

data chain : ∀ {x y n rho} -> path x y n rho -> Vec Vertex (suc n) -> Set where
  self : ∀ {x} -> chain (nil x) (x ∷ [])
  suc : ∀ {x y z n rs xs} {e : Edge x y} {rho : path y z n rs} ->
    chain rho xs ->
    chain (cons e rho) (x ∷ xs)

data cycle : ∀ {n vs xs} {x : Vertex} -> (p : path x x (suc n) xs) ->
  chain p vs -> Set where
  loops : ∀ {n xs ref vs} {p : path ref ref (suc n) xs} ->
    (c : chain p vs) ->
    cycle p c

pathAppend : ∀ {x y z m n xs ys}
           → path x y m xs
           → path y z n ys
           → path x z (m + n) (xs Data.Vec.++ ys)

pathAppend (nil x) p2 = p2
pathAppend (cons e p1) p2 = cons e (pathAppend p1 p2)

snocV : ∀ {a n} {A : Set a} → Vec A n → A → Vec A (suc n)
snocV []       a = a ∷ []
snocV (x ∷ xs) a = x ∷ snocV xs a

pathSnoc : ∀ {x y z k es}
         → path x y k es → (e : Edge y z)
         → path x z (suc k) (snocV es (mkDart e))
pathSnoc (nil x)       e = cons e (nil _)
pathSnoc (cons e' p)   e = cons e' (pathSnoc p e)

data cyclicTransform : ∀ {len} {x y xs ys} → Fin (len)
  → path x x len xs
  → path y y len ys
  → Set where
  self : ∀ {k x xs} {p : path x x (suc k) xs}
       → cyclicTransform zero p p
  rebase : ∀ {k : ℕ} {x y y' xs es m}
         → {p : path x x (suc k) xs}
         → {e : Edge y' y}
         → {p' : path y y' k es}
         → cyclicTransform (inject₁ m) p (cons e p')
         → cyclicTransform (suc m) p (pathSnoc p' e)

_≢_ : ∀ {a} {A : Set a} → A → A → Set a
x ≢ y = ¬ (x ≡ y)

data exhaust (s : Vertex) {n : ℕ}: ∀ {k} ->
    (input : Vec (Fin n × Vertex) k) → List (Fin n) → Set where
  nil   : exhaust s [] []
  keep : ∀ {i x xs pos} → x ≡ s →
         exhaust s xs pos →
         exhaust s ((i , x) ∷ xs) (i ∷ pos)
  drop : ∀ {i x xs pos} → x ≢ s →
         exhaust s xs pos →
         exhaust s ((i , x) ∷ xs) pos

data Selected (s : Vertex) {n k} {input : Vec (Fin n × Vertex) k} {pos : List (Fin n)}
             (ex : exhaust s input pos) : Fin n → Set where
  selected : (i : Fin n) → i ∈ pos → Selected s ex i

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

-- offset 0: triangle itself
step0 : cyclicTransform zero triangle triangle
step0 = self

step1 : cyclicTransform (suc zero) triangle
         (cons eBC (cons eCA (cons eAB (nil B))))
step1 = rebase self

step2 : cyclicTransform (suc (suc zero)) triangle
         (cons eCA (cons eAB (cons eBC (nil C))))
step2 = rebase (rebase self)

c2 : cyclicTransform (suc zero)
      (cons eCA (cons eAB (cons eBC (nil C))))
      triangle
c2 = rebase self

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
