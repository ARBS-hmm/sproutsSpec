module split where

open import core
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


data cyclicTransform : ∀ {len} {x y xs ys del1 del2} → Fin len
  → {p1 : path x x len xs} → chain p1 del1
  → {p2 : path y y len ys} → chain p2 del2
  → Set where

  self : ∀ {k} {x xs del} {p : path x x (suc k) xs} {c : chain p del}
       → cyclicTransform zero c c

  rebase : ∀ {k x y y' xs es m del1 del2 del3}
         → {p : path x x (suc k) xs}
         → {e : Edge y' y}
         → {p' : path y y' k es}
         → {c : chain p del1}
         → {sc : chain (cons e p') del2}
         → {ssc : chain (pathSnoc p' e) del3}
         → cyclicTransform (inject₁ m) c sc
         → cyclicTransform (suc m) c ssc

_≢_ : ∀ {a} {A : Set a} → A → A → Set a
x ≢ y = ¬ (x ≡ y)

data exhaust (s : Vertex) {n : ℕ} :
    ∀ {k} (input : Vec (Fin n × Vertex) k) (pos : List (Fin n)) → Set where
  nil  : exhaust s [] []
  keep : ∀ {k} {i x} {xs : Vec (Fin n × Vertex) k} {pos} → x ≡ s →
         exhaust s xs pos →
         exhaust s ((i , x) ∷ xs) (i ∷ pos)
  drop : ∀ {k} {i x} {xs : Vec (Fin n × Vertex) k} {pos} → x ≢ s →
         exhaust s xs pos →
         exhaust s ((i , x) ∷ xs) pos

data Selected (s : Vertex) {n k} {input : Vec (Fin n × Vertex) k} {pos : List (Fin n)}
             (ex : exhaust s input pos) : Fin n → Set where
  selected : (i : Fin n) → i ∈ pos → Selected s ex i


-- data chain : ∀ {x y n rho} -> path x y n rho -> Vec Vertex (suc n) -> Set where
--data exhaust (s : Vertex) {n : ℕ}: ∀ {k} ->
 --   (input : Vec (Fin n × Vertex) k) → List (Fin n) → Set where

enrich : ∀ {k} → Vec Vertex k → Vec (Fin k × Vertex) k
enrich []       = []
enrich (x ∷ xs) = (zero , x) ∷ map (λ { (i , y) → (suc i , y) }) (enrich xs)

{--
record chainBundle where
  constructor
  i : Fin n
  pin : Selected s ex i
  transform : cyclicTransform i del sbase
--}
--

record chainBundle
    {len : ℕ} {x : Vertex} {xs : Vec dart len}
    {p : path x x len xs} {vs : Vec Vertex (suc len)}
    (del : chain p vs) (s : Vertex)
    {pos : List (Fin len)}
    (ex : exhaust s (enrich (init vs)) pos)
    : Set where
  constructor mkBundle
  field
    i         : Fin len
    pin       : Selected s ex i
    {ys}      : Vec dart len
    {q}       : path s s len ys
    {ws}      : Vec Vertex (len)
    sbase     : chain q (s ∷ ws)
    transform : cyclicTransform i del sbase

{--
data boundaryMap : 
  r rotMap 

  end : boundaryMap r alpha [cyclebuffer : empty] [covered darts : all] 
  cons : boundaryMap r alpha buffer pending
    pop from pending, compute cycle c from the popped one

computeCycle : phi function -> head -> curr -> buffer -> 
computeCycle phi s c buff = if phi c == s return buff
  else computeCycle phi s (phi c) (cons c buff)

--}

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Data.Product using (Σ; _,_; proj₁; proj₂)

src : dart → Vertex
src (mkDart {u} {v} e) = u

tgt : dart → Vertex
tgt (mkDart {u} {v} e) = v

alpha : dart → dart
alpha (mkDart (mkEdge u v)) = mkDart (inv (mkEdge u v))
alpha (mkDart (inv e))      = mkDart e

phi : ∀ {n} → rotMap n → dart → dart
phi r d = sigma r (alpha d)

alpha-src : ∀ d → src (alpha d) ≡ tgt d
alpha-src (mkDart (mkEdge u v)) = refl
alpha-src (mkDart (inv e))      = refl

sigma-src : ∀ {n} (r : rotMap n) d → src (sigma r d) ≡ src d
sigma-src nil d = refl
sigma-src (cons c r0 rs) d = sigma-src rs d
sigma-src (cons c (r1 e₁) rs) d with mkDart e₁ dartEq d
... | yes refl = refl
... | no  _    = sigma-src rs d
sigma-src (cons c (r2 e₁ e₂) rs) d
  with mkDart e₁ dartEq d | mkDart e₂ dartEq d
... | yes refl | _        = refl
... | no  _    | yes refl = refl
... | no  _    | no  _    = sigma-src rs d
sigma-src (cons c (r3 e₁ e₂ e₃) rs) d
  with mkDart e₁ dartEq d | mkDart e₂ dartEq d | mkDart e₃ dartEq d
... | yes refl | _        | _        = refl
... | no  _    | yes refl | _        = refl
... | no  _    | no  _    | yes refl = refl
... | no  _    | no  _    | no  _    = sigma-src rs d

phi-src : ∀ {n} (r : rotMap n) d → src (phi r d) ≡ tgt d
phi-src r d = trans (sigma-src r (alpha d)) (alpha-src d)

snocDart : ∀ {x k} {vs : Vec dart k} (d : dart)
         → path x (src d) k vs
         → path x (tgt d) (suc k) (snocV vs d)
snocDart (mkDart e) acc = pathSnoc acc e

transport : ∀ {x y z k} {vs : Vec dart k} → y ≡ z → path x y k vs → path x z k vs
transport refl p = p

{-# TERMINATING #-}
cyclicRecurse : ∀ {n k} {vs : Vec dart k}
  → (r : rotMap n) → (base curr : dart)
  → (acc : path (src base) (src curr) k vs)
  → Σ ℕ (λ order → Σ (Vec dart order) (λ elem →
      path (src base) (src base) order elem))
cyclicRecurse {k = k} {vs = vs} r base curr acc
  with base dartEq curr
... | yes refl = k , vs , acc
... | no  _    =
  cyclicRecurse r base (phi r curr)
    (transport (sym (phi-src r curr)) (snocDart curr acc))

cyclic : ∀ {n} (r : rotMap n) (d : dart)
       → Σ ℕ (λ order → Σ (Vec dart order) (λ elem →
           path (src d) (src d) order elem))
cyclic r d =
  cyclicRecurse r d (phi r d)
    (transport (sym (phi-src r d)) (snocDart d (nil (src d))))

enumChains : ∀ {len x xs} {p : path x x len xs} {vs : Vec Vertex (suc len)}
           → (del : chain p vs)
           → (s : Vertex)
           → (pos : List (Fin len))
           → (ex : exhaust s (enrich (init vs)) pos)
           → Vec (chainBundle del s ex) (Data.List.length pos)
enumChains del s [] ex = []
enumChains del s (sindex ∷ pos) ex = {! !}

{--
a : (s : Vertex) -> 
  sbase : chain p (s :: rest) 
  ex : s (enrich del) pos
  Selected s ex i -- constraints it so that s always occurs at ith offset of del
  cyclicTransform i del sbase
--}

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

dAB dBA dBC dCB dCA dAC : dart
dAB = mkDart eAB
dBA = mkDart (inv eAB)
dBC = mkDart eBC
dCB = mkDart (inv eBC)
dCA = mkDart eCA
dAC = mkDart (inv eCA)

triRot : rotMap 3
triRot = cons A (r2 eAB (inv eCA) {atomD} {dualD})
       (cons B (r2 eBC (inv eAB) {atomD} {dualD})
       (cons C (r2 eCA (inv eBC) {atomD} {dualD}) nil))

test-len : proj₁ (cyclic triRot dAB) ≡ 3
test-len = refl

test-darts : proj₁ (proj₂ (cyclic triRot dAB)) ≡ dAB ∷ dBC ∷ dCA ∷ []
test-darts = refl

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
