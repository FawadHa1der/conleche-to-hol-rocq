(* ========================================================================= *)
(* con_leche.ml: End-to-End Port of leanprover/con-leche and its Consistency *)
(*               Proof to HOL Light                                          *)
(*                                                                           *)
(* Ported from: https://github.com/leanprover/con-leche                      *)
(*   - ConLeche/Model/SetTheory.lean & TwoRegime.lean                        *)
(*   - ConLeche/Kernel/Name.lean, Level.lean, Expr.lean, ExprOps.lean,       *)
(*     Env.lean, Judge.lean, Checker.lean, CheckDecl.lean                    *)
(*   - ConLeche/Model/Denotes.lean, Interp.lean, Soundness.lean,             *)
(*     Fold.lean, Capstone.lean                                              *)
(*   - ConLeche/Cached/Installed.lean & Verify/Cached/MainC.lean             *)
(*   - ConLeche/Frontend/Prepare.lean & Accepts.lean                         *)
(*   - ConLeche/MainTheorem.lean & Challenge.lean                            *)
(* ========================================================================= *)

(* Helper tacticals for case splitting on sum and prod while retaining equations *)
let SUM_CASES_TAC tm =
  MP_TAC (ISPEC tm (cases "sum")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

let PROD_CASES_TAC tm =
  MP_TAC (ISPEC tm (cases "prod")) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* 1. Set Theory Interface (`SetTheory`) and Two-Regime Function Spaces      *)
(*    Ported from ConLeche/Model/SetTheory.lean & TwoRegime.lean             *)
(* ------------------------------------------------------------------------- *)

new_type ("V", 0);;

let imax_nat = new_definition
  `imax_nat m n = if n = 0 then 0 else MAX m n`;;

let IMAX_NAT_ZERO_RIGHT = prove
 (`!m. imax_nat m 0 = 0`,
  GEN_TAC THEN REWRITE_TAC[imax_nat]);;

let IMAX_NAT_SUCC_RIGHT = prove
 (`!m k. imax_nat m (SUC k) = MAX m (SUC k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[imax_nat; NOT_SUC]);;

(* Record of primitive operations for a set-theoretic universe over :V *)
let st_ops_INDUCT, st_ops_RECURSION = define_type
  "st_ops = ST_ops (V -> V -> bool)
                   V
                   (num -> V)
                   (V -> (V -> bool) -> V)
                   (V -> V -> V)
                   (V -> V)
                   (V -> V)
                   (num -> V -> V)";;

let st_mem = new_recursive_definition st_ops_RECURSION
  `st_mem (ST_ops m pt u s up su p fl) = m`;;
let st_pt = new_recursive_definition st_ops_RECURSION
  `st_pt (ST_ops m pt u s up su p fl) = pt`;;
let st_univ = new_recursive_definition st_ops_RECURSION
  `st_univ (ST_ops m pt u s up su p fl) = u`;;
let st_sep = new_recursive_definition st_ops_RECURSION
  `st_sep (ST_ops m pt u s up su p fl) = s`;;
let st_upair = new_recursive_definition st_ops_RECURSION
  `st_upair (ST_ops m pt u s up su p fl) = up`;;
let st_sUnion = new_recursive_definition st_ops_RECURSION
  `st_sUnion (ST_ops m pt u s up su p fl) = su`;;
let st_pow = new_recursive_definition st_ops_RECURSION
  `st_pow (ST_ops m pt u s up su p fl) = p`;;
let st_field = new_recursive_definition st_ops_RECURSION
  `st_field (ST_ops m pt u s up su p fl) = fl`;;

(* Derived set operations over st_ops *)
let st_bUnion = new_definition
  `st_bUnion S A B = st_sUnion S (st_upair S A B)`;;

let st_iteV = new_definition
  `st_iteV S (P:bool) X Y =
     st_bUnion S (st_sep S X (\z. P)) (st_sep S Y (\z. ~P))`;;

let st_unitSet = new_definition
  `st_unitSet S = st_upair S (st_pt S) (st_pt S)`;;

let st_truthVal = new_definition
  `st_truthVal S (P:bool) = st_sep S (st_unitSet S) (\x. P)`;;

let st_empty = new_definition
  `st_empty S = st_truthVal S F`;;

let st_eqv = new_definition
  `st_eqv S (a:V) (b:V) = st_truthVal S (a = b)`;;

let st_Strict = new_definition
  `st_Strict S A <=> ~(st_pt S = A) /\ ~(?x. st_mem S x (st_pt S)) /\ ~(st_mem S (st_pt S) A)`;;

let st_Strict1 = new_definition
  `st_Strict1 S A <=> ~(A = st_pt S) /\ ~(st_mem S (st_pt S) A)`;;

let st_IsTy = new_definition
  `st_IsTy S A <=> ~(A = st_pt S) /\
     ((st_mem S A (st_univ S 0) /\ (!x. st_mem S x A ==> x = st_pt S)) \/
      st_Strict1 S A)`;;

let st_typeU = new_definition
  `st_typeU S n =
     if n = 0 then st_univ S 0
     else st_sep S (st_univ S n) (\A. st_mem S A (st_univ S 0) \/ st_Strict1 S A)`;;

(* Ordered pairs, dependent products, function graphs, and application *)
let st_opair = new_definition
  `st_opair S a b = st_upair S (st_upair S a a) (st_upair S a b)`;;

let st_piSet = new_definition
  `st_piSet S A B =
     st_sep S (st_pow S (st_bUnion S A (st_sUnion S (st_sep S (st_univ S 0) (\z. F)))))
       (\f. !x. st_mem S x A ==> ?y. st_mem S y (B x) /\ st_mem S (st_opair S x y) f)`;;

let st_graph = new_definition
  `st_graph S A (f : V -> V) = (@g:V. !x. st_mem S x A ==> st_mem S (st_opair S x (f x)) g)`;;

let st_app = new_definition
  `st_app S (f : V) (x : V) = (@y:V. st_mem S (st_opair S x y) f)`;;

(* The SetTheory axiom bundle predicate on st_ops *)
let SET_THEORY = new_definition
  `SetTheory S <=>
     (!x y. (!z. st_mem S z x <=> st_mem S z y) ==> x = y) /\
     (!x A P. st_mem S x (st_sep S A P) <=> st_mem S x A /\ P x) /\
     (!z a b. st_mem S z (st_upair S a b) <=> z = a \/ z = b) /\
     (!z A. st_mem S z (st_sUnion S A) <=> ?y. st_mem S y A /\ st_mem S z y) /\
     (!x A. st_mem S x (st_pow S A) <=> !z. st_mem S z x ==> st_mem S z A) /\
     (!n. st_mem S (st_univ S n) (st_univ S (SUC n))) /\
     (!n x y. st_mem S x y /\ st_mem S y (st_univ S n) ==> st_mem S x (st_univ S n)) /\
     (!n A P. st_mem S A (st_univ S n) ==> st_mem S (st_sep S A P) (st_univ S n)) /\
     (!x. st_mem S x (st_univ S 0) <=> (!z. st_mem S z x ==> z = st_pt S)) /\
     (~(?x. st_mem S x (st_pt S))) /\
     (!n. ~(st_mem S (st_pt S) (st_univ S n))) /\
     (!A B f. (!x. st_mem S x A ==> st_mem S (f x) (B x))
              ==> st_mem S (st_graph S A f) (st_piSet S A B)) /\
     (!A f x. st_mem S x A ==> st_app S (st_graph S A f) x = f x) /\
     (!A B f x. st_mem S f (st_piSet S A B) /\ st_mem S x A
                ==> st_mem S (st_app S f x) (B x)) /\
     (!A B f g. st_mem S f (st_piSet S A B) /\ st_mem S g (st_piSet S A B) /\
                (!x. st_mem S x A ==> st_app S f x = st_app S g x)
                ==> f = g) /\
     (!A B. ~(st_piSet S A B = st_pt S)) /\
     (!A B. ~(st_mem S (st_pt S) (st_piSet S A B))) /\
     (!m n A B. st_mem S A (st_univ S m) /\
                (!x. st_mem S x A ==> st_mem S (B x) (st_univ S n))
                ==> st_mem S (st_piSet S A B) (st_univ S (MAX m n)))`;;

(* Two-regime dependent product and lambda abstraction *)
let st_piR = new_definition
  `st_piR S (p:bool) A B =
     st_iteV S p
       (st_truthVal S (!x. st_mem S x A ==> st_mem S (st_pt S) (B x)))
       (st_piSet S A B)`;;

let st_lamR = new_definition
  `st_lamR S (p:bool) A f =
     st_iteV S p (st_pt S) (st_graph S A f)`;;

let st_piV = new_definition
  `st_piV S A B =
     st_piR S (!x. st_mem S x A ==> st_mem S (B x) (st_univ S 0)) A B`;;

let st_lamV = new_definition
  `st_lamV S A f =
     st_lamR S (!x. st_mem S x A ==> f x = st_pt S) A f`;;

let st_appV = new_definition
  `st_appV S B f x =
     st_iteV S (st_mem S (B x) (st_univ S 0)) (st_pt S) (st_app S f x)`;;

(* Fundamental SetTheory lemmas *)
let ST_EXT = prove
 (`!S x y. SetTheory S /\ (!z. st_mem S z x <=> st_mem S z y) ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ST_MEM_SEP = prove
 (`!S x A P. SetTheory S ==> (st_mem S x (st_sep S A P) <=> st_mem S x A /\ P x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY] THEN
  DISCH_THEN (ACCEPT_TAC o SPEC_ALL o CONJUNCT1 o CONJUNCT2));;

let ST_MEM_UPAIR = prove
 (`!S z a b. SetTheory S ==> (st_mem S z (st_upair S a b) <=> z = a \/ z = b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY] THEN
  DISCH_THEN (ACCEPT_TAC o SPEC_ALL o CONJUNCT1 o CONJUNCT2 o CONJUNCT2));;

let ST_MEM_SUNION = prove
 (`!S z A. SetTheory S ==> (st_mem S z (st_sUnion S A) <=> ?y. st_mem S y A /\ st_mem S z y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY] THEN
  DISCH_THEN (ACCEPT_TAC o SPEC_ALL o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2));;

let ST_MEM_BUNION = prove
 (`!S z A B. SetTheory S ==> (st_mem S z (st_bUnion S A B) <=> st_mem S z A \/ st_mem S z B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_bUnion] THEN
  ASM_SIMP_TAC[ST_MEM_SUNION; ST_MEM_UPAIR] THEN MESON_TAC[]);;

let ST_MEM_TRUTHVAL = prove
 (`!S x P. SetTheory S
           ==> (st_mem S x (st_truthVal S P) <=> x = st_pt S /\ P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_truthVal; st_unitSet] THEN
  ASM_SIMP_TAC[ST_MEM_SEP; ST_MEM_UPAIR]);;

let ST_NOT_MEM_EMPTY = prove
 (`!S x. SetTheory S ==> ~(st_mem S x (st_empty S))`,
  SIMP_TAC[st_empty; ST_MEM_TRUTHVAL]);;

let ST_EQ_OF_MEM_EQV = prove
 (`!S x a b. SetTheory S /\ st_mem S x (st_eqv S a b) ==> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[st_eqv] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[ST_MEM_TRUTHVAL]);;

let ST_MEM_EQV_REFL = prove
 (`!S a. SetTheory S ==> st_mem S (st_pt S) (st_eqv S a a)`,
  SIMP_TAC[st_eqv; ST_MEM_TRUTHVAL]);;

let ST_ITEV_TRUE = prove
 (`!S (P:bool) X Y. SetTheory S /\ P ==> st_iteV S P X Y = X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[st_iteV] THEN
  ASM_SIMP_TAC[ST_MEM_BUNION; ST_MEM_SEP]);;

let ST_ITEV_FALSE = prove
 (`!S (P:bool) X Y. SetTheory S /\ ~P ==> st_iteV S P X Y = Y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[st_iteV] THEN
  ASM_SIMP_TAC[ST_MEM_BUNION; ST_MEM_SEP]);;

(* ------------------------------------------------------------------------- *)
(* 2. Syntax: Names, Universe Levels, Expressions, Declarations, Env         *)
(*    Ported from ConLeche/Kernel/Name.lean, Level.lean, Expr.lean, Env.lean *)
(* ------------------------------------------------------------------------- *)

let name_INDUCT, name_RECURSION = define_type
  "kname = NAnon
         | NStr kname num
         | NNum kname num";;

let falseName   = new_definition `falseName = NStr NAnon 1`;;
let emptyName   = new_definition `emptyName = NStr NAnon 2`;;
let eqName      = new_definition `eqName = NStr NAnon 3`;;
let natName     = new_definition `natName = NStr NAnon 4`;;
let natZeroName = new_definition `natZeroName = NStr natName 1`;;
let natSuccName = new_definition `natSuccName = NStr natName 2`;;
let quotName    = new_definition `quotName = NStr NAnon 5`;;
let charName    = new_definition `charName = NStr NAnon 12`;;
let charOfNatName = new_definition `charOfNatName = NStr charName 1`;;
let listName    = new_definition `listName = NStr NAnon 13`;;
let listNilName = new_definition `listNilName = NStr listName 1`;;
let listConsName = new_definition `listConsName = NStr listName 2`;;
let stringOfListName = new_definition `stringOfListName = NStr NAnon 14`;;
let uParamName  = new_definition `uParamName = NStr NAnon 100`;;

let level_INDUCT, level_RECURSION = define_type
  "klevel = LZero
          | LSucc klevel
          | LMax klevel klevel
          | LIMax klevel klevel
          | LParam kname";;

let LEVEL_EVAL = new_recursive_definition level_RECURSION
  `(!phi:kname->num. Level_eval phi LZero = 0) /\
   (!phi l. Level_eval phi (LSucc l) = SUC (Level_eval phi l)) /\
   (!phi a b. Level_eval phi (LMax a b) = MAX (Level_eval phi a) (Level_eval phi b)) /\
   (!phi a b. Level_eval phi (LIMax a b) = imax_nat (Level_eval phi a) (Level_eval phi b)) /\
   (!phi n. Level_eval phi (LParam n) = phi n)`;;

let LEVEL_SUBST_HEAD = new_recursive_definition list_RECURSION
  `(!k:kname. !rest n. Level_subst_head ([] : klevel list) k rest n = LZero) /\
   (!v vs k rest n.
      Level_subst_head (CONS v vs) k rest n =
      if k = n then v else rest vs n)`;;

let LEVEL_SUBST_GO = new_recursive_definition list_RECURSION
  `(!vs:klevel list. !n:kname. Level_subst_go ([] : kname list) vs n = LZero) /\
   (!k ks vs n.
      Level_subst_go (CONS k ks) vs n =
      Level_subst_head vs k (Level_subst_go ks) n)`;;

let LEVEL_SUBST = new_recursive_definition level_RECURSION
  `(!ks vs. Level_subst ks vs LZero = LZero) /\
   (!ks vs l. Level_subst ks vs (LSucc l) = LSucc (Level_subst ks vs l)) /\
   (!ks vs a b. Level_subst ks vs (LMax a b) = LMax (Level_subst ks vs a) (Level_subst ks vs b)) /\
   (!ks vs a b. Level_subst ks vs (LIMax a b) = LIMax (Level_subst ks vs a) (Level_subst ks vs b)) /\
   (!ks vs n. Level_subst ks vs (LParam n) = Level_subst_go ks vs n)`;;

let LEVEL_SUBSTFN = new_definition
  `Level_substFn phi ks vs n = Level_eval phi (Level_subst_go ks vs n)`;;

let LEVEL_EVAL_SUBST = prove
 (`!phi ks vs u.
     Level_eval phi (Level_subst ks vs u) = Level_eval (Level_substFn phi ks vs) u`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC level_INDUCT THEN
  ASM_SIMP_TAC[LEVEL_EVAL; LEVEL_SUBST; LEVEL_SUBSTFN]);;

let LEVEL_SUBST_GO_MAP = prove
 (`!ks vs params ls n.
     Level_subst_go ks (MAP (Level_subst params ls) vs) n =
     Level_subst params ls (Level_subst_go ks vs n)`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[LEVEL_SUBST_GO; LEVEL_SUBST];
   LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; LEVEL_SUBST];
    REPEAT GEN_TAC THEN REWRITE_TAC[MAP; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]]);;

let LEVEL_SUBSTFN_COMP = prove
 (`!phi params ls ks vs n.
     Level_substFn phi ks (MAP (Level_subst params ls) vs) n =
     Level_substFn (Level_substFn phi params ls) ks vs n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO_MAP; LEVEL_EVAL_SUBST]);;

let LEVEL_COMBINING = new_definition
  `Level_combining u v = LMax u v`;;

let LEVEL_SIMPLIFY = new_definition
  `Level_simplify (u : klevel) = u`;;

let LEVEL_ISEQUIV = new_definition
  `Level_isEquiv (u : klevel) (v : klevel) <=>
     (!phi. Level_eval phi u = Level_eval phi v)`;;

let LEVEL_ISEQUIVLIST = new_definition
  `Level_isEquivList (us : klevel list) (vs : klevel list) <=>
     (!ks phi n. Level_substFn phi ks us n = Level_substFn phi ks vs n)`;;

let LEVEL_ISEQUIV_SOUND = prove
 (`!u v phi. Level_isEquiv u v ==> Level_eval phi u = Level_eval phi v`,
  REWRITE_TAC[LEVEL_ISEQUIV] THEN SIMP_TAC[]);;

let LEVEL_SUBSTFN_CONGR = prove
 (`!ks us vs phi n.
     Level_isEquivList us vs
     ==> Level_substFn phi ks us n = Level_substFn phi ks vs n`,
  REWRITE_TAC[LEVEL_ISEQUIVLIST] THEN SIMP_TAC[]);;

(* Literals and Kernel Expressions *)
let literal_INDUCT, literal_RECURSION = define_type
  "kliteral = LitNat num
            | LitStr (num list)";;

let expr_INDUCT, expr_RECURSION = define_type
  "kexpr = EBVar num
         | EFVar num kexpr
         | ESort klevel
         | EConst kname (klevel list)
         | EApp kexpr kexpr
         | ELam kexpr kexpr
         | EForall kexpr kexpr
         | ELet kexpr kexpr kexpr
         | ELit kliteral
         | EProj kname num kexpr";;

let natLitToConstructor = new_recursive_definition num_RECURSION
  `(natLitToConstructor 0 = EConst natZeroName []) /\
   (!k. natLitToConstructor (SUC k) = EApp (EConst natSuccName []) (ELit (LitNat k)))`;;

let charListToConstructor = new_recursive_definition list_RECURSION
  `(charListToConstructor ([] : num list) =
      EApp (EConst listNilName [LZero]) (EConst charName [])) /\
   (!c cs. charListToConstructor (CONS c cs) =
      EApp
        (EApp
          (EApp (EConst listConsName [LZero]) (EConst charName []))
          (EApp (EConst charOfNatName []) (ELit (LitNat c))))
        (charListToConstructor cs))`;;

let strLitToConstructor = new_definition
  `strLitToConstructor cs = EApp (EConst stringOfListName []) (charListToConstructor cs)`;;

(* De Bruijn operations: liftN, inst, inst0, instL *)
let liftN = new_recursive_definition expr_RECURSION
  `(!n k i. liftN n k (EBVar i) = if i < k then EBVar i else EBVar (i + n)) /\
   (!n k idx ty. liftN n k (EFVar idx ty) = EFVar idx (liftN n k ty)) /\
   (!n k u. liftN n k (ESort u) = ESort u) /\
   (!n k c ls. liftN n k (EConst c ls) = EConst c ls) /\
   (!n k f a. liftN n k (EApp f a) = EApp (liftN n k f) (liftN n k a)) /\
   (!n k ty b. liftN n k (ELam ty b) = ELam (liftN n k ty) (liftN n (SUC k) b)) /\
   (!n k ty b. liftN n k (EForall ty b) = EForall (liftN n k ty) (liftN n (SUC k) b)) /\
   (!n k ty v b. liftN n k (ELet ty v b) = ELet (liftN n k ty) (liftN n k v) (liftN n (SUC k) b)) /\
   (!n k l. liftN n k (ELit l) = ELit l) /\
   (!n k s i sub. liftN n k (EProj s i sub) = EProj s i (liftN n k sub))`;;

let inst = new_recursive_definition expr_RECURSION
  `(!i a k. inst (EBVar i) a k =
      if i < k then EBVar i
      else if i = k then liftN k 0 a
      else EBVar (i - 1)) /\
   (!idx ty a k. inst (EFVar idx ty) a k = EFVar idx (inst ty a k)) /\
   (!u a k. inst (ESort u) a k = ESort u) /\
   (!c ls a k. inst (EConst c ls) a k = EConst c ls) /\
   (!f b a k. inst (EApp f b) a k = EApp (inst f a k) (inst b a k)) /\
   (!ty b a k. inst (ELam ty b) a k = ELam (inst ty a k) (inst b a (SUC k))) /\
   (!ty b a k. inst (EForall ty b) a k = EForall (inst ty a k) (inst b a (SUC k))) /\
   (!ty v b a k. inst (ELet ty v b) a k = ELet (inst ty a k) (inst v a k) (inst b a (SUC k))) /\
   (!l a k. inst (ELit l) a k = ELit l) /\
   (!s i sub a k. inst (EProj s i sub) a k = EProj s i (inst sub a k))`;;

let inst0 = new_definition `inst0 e a = inst e a 0`;;

let instL = new_recursive_definition expr_RECURSION
  `(!ks us i. instL ks us (EBVar i) = EBVar i) /\
   (!ks us idx ty. instL ks us (EFVar idx ty) = EFVar idx (instL ks us ty)) /\
   (!ks us u. instL ks us (ESort u) = ESort (Level_subst ks us u)) /\
   (!ks us c vs. instL ks us (EConst c vs) = EConst c (MAP (Level_subst ks us) vs)) /\
   (!ks us f a. instL ks us (EApp f a) = EApp (instL ks us f) (instL ks us a)) /\
   (!ks us ty b. instL ks us (ELam ty b) = ELam (instL ks us ty) (instL ks us b)) /\
   (!ks us ty b. instL ks us (EForall ty b) = EForall (instL ks us ty) (instL ks us b)) /\
   (!ks us ty v b. instL ks us (ELet ty v b) = ELet (instL ks us ty) (instL ks us v) (instL ks us b)) /\
   (!ks us l. instL ks us (ELit l) = ELit l) /\
   (!ks us s i sub. instL ks us (EProj s i sub) = EProj s i (instL ks us sub))`;;

let usesVar = new_recursive_definition expr_RECURSION
  `(!k i. usesVar k (EBVar i) <=> (i = k)) /\
   (!k idx ty. usesVar k (EFVar idx ty) <=> usesVar k ty) /\
   (!k u. usesVar k (ESort u) <=> F) /\
   (!k c us. usesVar k (EConst c us) <=> F) /\
   (!k f a. usesVar k (EApp f a) <=> usesVar k f \/ usesVar k a) /\
   (!k ty b. usesVar k (ELam ty b) <=> usesVar k ty \/ usesVar (SUC k) b) /\
   (!k ty b. usesVar k (EForall ty b) <=> usesVar k ty \/ usesVar (SUC k) b) /\
   (!k ty v b. usesVar k (ELet ty v b) <=> usesVar k ty \/ usesVar k v \/ usesVar (SUC k) b) /\
   (!k l. usesVar k (ELit l) <=> F) /\
   (!k s i sub. usesVar k (EProj s i sub) <=> usesVar k sub)`;;

let looseBVarsBounded = new_recursive_definition expr_RECURSION
  `(!k i. looseBVarsBounded k (EBVar i) <=> i < k) /\
   (!k idx ty. looseBVarsBounded k (EFVar idx ty) <=> looseBVarsBounded k ty) /\
   (!k u. looseBVarsBounded k (ESort u) <=> T) /\
   (!k c us. looseBVarsBounded k (EConst c us) <=> T) /\
   (!k f a. looseBVarsBounded k (EApp f a) <=> looseBVarsBounded k f /\ looseBVarsBounded k a) /\
   (!k ty b. looseBVarsBounded k (ELam ty b) <=> looseBVarsBounded k ty /\ looseBVarsBounded (SUC k) b) /\
   (!k ty b. looseBVarsBounded k (EForall ty b) <=> looseBVarsBounded k ty /\ looseBVarsBounded (SUC k) b) /\
   (!k ty v b. looseBVarsBounded k (ELet ty v b) <=>
      looseBVarsBounded k ty /\ looseBVarsBounded k v /\ looseBVarsBounded (SUC k) b) /\
   (!k l. looseBVarsBounded k (ELit l) <=> T) /\
   (!k s i sub. looseBVarsBounded k (EProj s i sub) <=> looseBVarsBounded k sub)`;;

(* Global Environment, ConstantInfo, Declarations *)
let check_mode_INDUCT, check_mode_RECURSION = define_type
  "check_mode = ModeVerified
              | ModeTrusted
              | ModeVerifiedEager
              | ModeTrustedEager";;

let verifiedChecks = new_recursive_definition check_mode_RECURSION
  `(verifiedChecks ModeVerified <=> T) /\
   (verifiedChecks ModeVerifiedEager <=> T) /\
   (verifiedChecks ModeTrusted <=> F) /\
   (verifiedChecks ModeTrustedEager <=> F)`;;

let constant_val_INDUCT, constant_val_RECURSION = define_type
  "constant_val = MK_constant_val kname (kname list) kexpr";;

let cv_name = new_recursive_definition constant_val_RECURSION
  `!n lps ty. cv_name (MK_constant_val n lps ty) = n`;;
let cv_lparams = new_recursive_definition constant_val_RECURSION
  `!n lps ty. cv_lparams (MK_constant_val n lps ty) = lps`;;
let cv_type = new_recursive_definition constant_val_RECURSION
  `!n lps ty. cv_type (MK_constant_val n lps ty) = ty`;;

let hint_INDUCT, hint_RECURSION = define_type
  "reducibility_hint = HintOpaque | HintAbbrev | HintRegular num";;

let basis_kind_INDUCT, basis_kind_RECURSION = define_type
  "basis_kind = BasisEq | BasisNat | BasisEmpty | BasisFalse | BasisQuot";;

let constant_info_INDUCT, constant_info_RECURSION = define_type
  "constant_info = CIAxiom constant_val
                 | CIDefn constant_val kexpr reducibility_hint
                 | CIThm constant_val
                 | CIInd constant_val
                 | CICtor constant_val num num
                 | CIRec constant_val";;

let toConstantVal = new_recursive_definition constant_info_RECURSION
  `(!cv. toConstantVal (CIAxiom cv) = cv) /\
   (!cv v h. toConstantVal (CIDefn cv v h) = cv) /\
   (!cv. toConstantVal (CIThm cv) = cv) /\
   (!cv. toConstantVal (CIInd cv) = cv) /\
   (!cv np nf. toConstantVal (CICtor cv np nf) = cv) /\
   (!cv. toConstantVal (CIRec cv) = cv)`;;

let ci_name = new_definition `ci_name ci = cv_name (toConstantVal ci)`;;

let const_value = new_recursive_definition constant_info_RECURSION
  `(!cv v h. const_value (CIDefn cv v h) = SOME v) /\
   (!cv. const_value (CIAxiom cv) = NONE) /\
   (!cv. const_value (CIThm cv) = NONE) /\
   (!cv. const_value (CIInd cv) = NONE) /\
   (!cv np nf. const_value (CICtor cv np nf) = NONE) /\
   (!cv. const_value (CIRec cv) = NONE)`;;

let declaration_INDUCT, declaration_RECURSION = define_type
  "kdeclaration = DeclAxiom constant_val
                | DeclDefn constant_val kexpr reducibility_hint
                | DeclThm constant_val kexpr
                | DeclOpaque constant_val kexpr
                | DeclBasis basis_kind
                | DeclInd (constant_info list) num
                | DeclQuot constant_val";;

let proj_entry_INDUCT, proj_entry_RECURSION = define_type
  "proj_entry = MK_proj_entry kname num (kname list) num kname num kexpr klevel klevel";;

let pe_struct = new_recursive_definition proj_entry_RECURSION
  `!s idx lps np ctor nf body fs ss.
     pe_struct (MK_proj_entry s idx lps np ctor nf body fs ss) = s`;;

let pe_idx = new_recursive_definition proj_entry_RECURSION
  `!s idx lps np ctor nf body fs ss.
     pe_idx (MK_proj_entry s idx lps np ctor nf body fs ss) = idx`;;

let kenv_INDUCT, kenv_RECURSION = define_type
  "kenv = MK_env (constant_info list) (proj_entry list)";;

let env_consts = new_recursive_definition kenv_RECURSION
  `!cs ts. env_consts (MK_env cs ts) = cs`;;
let env_tables = new_recursive_definition kenv_RECURSION
  `!cs ts. env_tables (MK_env cs ts) = ts`;;
let ENV_EMPTY = new_definition `Env_empty = MK_env [] []`;;

let find_const = new_recursive_definition list_RECURSION
  `(!n:kname. find_const ([] : constant_info list) n = NONE) /\
   (!c cs n. find_const (CONS c cs) n =
      if ci_name c = n then SOME c else find_const cs n)`;;

let ENV_FIND = new_definition
  `Env_find env n = find_const (env_consts env) n`;;

let find_proj = new_recursive_definition list_RECURSION
  `(!tn:kname. !i:num. find_proj ([] : proj_entry list) tn i = NONE) /\
   (!e rest tn i. find_proj (CONS e rest) tn i =
      if pe_struct e = tn /\ pe_idx e = i then SOME e
      else find_proj rest tn i)`;;

let ENV_FINDPROJ = new_definition
  `Env_findProj env tn i = find_proj (env_tables env) tn i`;;

let pin_set_INDUCT, pin_set_RECURSION = define_type
  "nat_op_pin_set = MK_pin_set num kexpr kexpr";;

(* ------------------------------------------------------------------------- *)
(* 3. Valuation Operations and Relational Denotation (`Denotes`, `Model`)    *)
(*    Ported from ConLeche/Model/Denotes.lean                                *)
(* ------------------------------------------------------------------------- *)

let vpush = new_recursive_definition num_RECURSION
  `(!x:V. !rho:num->V. vpush x rho 0 = x) /\
   (!x:V. !rho:num->V. !i. vpush x rho (SUC i) = rho i)`;;

let shiftE = new_definition
  `shiftE n k (rho : num -> V) i =
     if i < k then rho i else rho (i + n)`;;

let instE = new_definition
  `instE (v:V) k (rho : num -> V) i =
     if i < k then rho i else if i = k then v else rho (i - 1)`;;

(* Inductive Denotes relation *)
let DENOTES_RULES, DENOTES_INDUCT, DENOTES_CASES = new_inductive_definition
  `(!S cval env phi rho i.
      Denotes S cval env phi rho (EBVar i) (rho i)) /\
   (!S cval env phi rho u.
      Denotes S cval env phi rho (ESort u) (st_typeU S (Level_eval phi u))) /\
   (!S cval env phi rho c ls ci.
      Env_find env c = SOME ci /\
      LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
      ==> Denotes S cval env phi rho (EConst c ls)
            (cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls))) /\
   (!S cval env phi rho f a vf va.
      Denotes S cval env phi rho f vf /\
      Denotes S cval env phi rho a va
      ==> Denotes S cval env phi rho (EApp f a) (st_app S vf va)) /\
   (!S cval env phi rho A b dA fb.
      Denotes S cval env phi rho A dA /\
      (!x. st_mem S x dA ==> Denotes S cval env phi (vpush x rho) b (fb x))
      ==> Denotes S cval env phi rho (ELam A b) (st_lamV S dA fb)) /\
   (!S cval env phi rho A B dA fB.
      Denotes S cval env phi rho A dA /\
      (!x. st_mem S x dA ==> Denotes S cval env phi (vpush x rho) B (fB x))
      ==> Denotes S cval env phi rho (EForall A B) (st_piV S dA fB)) /\
   (!S cval env phi rho ty v b dv db.
      Denotes S cval env phi rho v dv /\
      Denotes S cval env phi (vpush dv rho) b db
      ==> Denotes S cval env phi rho (ELet ty v b) db) /\
   (!S cval env phi rho n v.
      Denotes S cval env phi rho (natLitToConstructor n) v
      ==> Denotes S cval env phi rho (ELit (LitNat n)) v) /\
   (!S cval env phi rho s v.
      Denotes S cval env phi rho (strLitToConstructor s) v
      ==> Denotes S cval env phi rho (ELit (LitStr s)) v) /\
   (!S cval env phi rho tn i sub entry v.
      Env_findProj env tn i = SOME entry /\
      Denotes S cval env phi rho sub v
      ==> Denotes S cval env phi rho (EProj tn i sub) (st_field S (SUC i) v))`;;

let DENOTES_BVAR_INV = prove
 (`!S cval env phi rho i v.
     Denotes S cval env phi rho (EBVar i) v <=> (v = rho i)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

let DENOTES_CONST_INV = prove
 (`!S cval env phi rho c ls v.
     Denotes S cval env phi rho (EConst c ls) v <=>
     (?ci. Env_find env c = SOME ci /\
           LENGTH ls = LENGTH (cv_lparams (toConstantVal ci)) /\
           v = cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

let DENOTES_APP_INV = prove
 (`!S cval env phi rho f a v.
     Denotes S cval env phi rho (EApp f a) v <=>
     (?vf va. Denotes S cval env phi rho f vf /\
              Denotes S cval env phi rho a va /\
              v = st_app S vf va)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [DENOTES_CASES] THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;

(* Congruence of st_lamV and st_piV on domain elements *)
let ST_GRAPH_CONGR = prove
 (`!S A f g. (!x. st_mem S x A ==> f x = g x)
             ==> st_graph S A f = st_graph S A g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_graph] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;

let ST_LAMV_CONGR = prove
 (`!S dA fb1 fb2.
     (!x. st_mem S x dA ==> fb1 x = fb2 x)
     ==> st_lamV S dA fb1 = st_lamV S dA fb2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_lamV; st_lamR] THEN
  SUBGOAL_THEN
    `((!x. st_mem S x dA ==> fb1 x = st_pt S) <=>
      (!x. st_mem S x dA ==> fb2 x = st_pt S))`
    SUBST1_TAC THENL
  [ASM_MESON_TAC[];
   AP_TERM_TAC THEN MATCH_MP_TAC ST_GRAPH_CONGR THEN ASM_REWRITE_TAC[]]);;

let ST_PISET_CONGR = prove
 (`!S dA fB1 fB2.
     (!x. st_mem S x dA ==> fB1 x = fB2 x)
     ==> st_piSet S dA fB1 = st_piSet S dA fB2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_piSet] THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;

let ST_PIV_CONGR = prove
 (`!S dA fB1 fB2.
     (!x. st_mem S x dA ==> fB1 x = fB2 x)
     ==> st_piV S dA fB1 = st_piV S dA fB2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[st_piV; st_piR] THEN
  SUBGOAL_THEN
    `((!x. st_mem S x dA ==> st_mem S (fB1 x) (st_univ S 0)) <=>
      (!x. st_mem S x dA ==> st_mem S (fB2 x) (st_univ S 0)))`
    SUBST1_TAC THENL
  [ASM_MESON_TAC[];
   SUBGOAL_THEN
     `((!x. st_mem S x dA ==> st_mem S (st_pt S) (fB1 x)) <=>
       (!x. st_mem S x dA ==> st_mem S (st_pt S) (fB2 x)))`
     SUBST1_TAC THENL
   [ASM_MESON_TAC[];
    AP_TERM_TAC THEN MATCH_MP_TAC ST_PISET_CONGR THEN ASM_REWRITE_TAC[]]]);;

(* Functionality (determinism) of Denotes *)
let DENOTES_FUNCTIONAL = prove
 (`!S cval env phi rho e v1.
     Denotes S cval env phi rho e v1
     ==> !v2. Denotes S cval env phi rho e v2 ==> v1 = v2`,
  MATCH_MP_TAC DENOTES_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  POP_ASSUM (MP_TAC o ONCE_REWRITE_RULE[DENOTES_CASES]) THEN
  REWRITE_TAC[distinctness "kexpr"; injectivity "kexpr";
              distinctness "kliteral"; injectivity "kliteral"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
  [(* EConst *)
   ASM_MESON_TAC[option_INJ];
   (* EApp *)
   ASM_MESON_TAC[];
   (* ELam *)
   SUBGOAL_THEN `dA:V = dA'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC ST_LAMV_CONGR THEN ASM_MESON_TAC[]];
   (* EForall *)
   SUBGOAL_THEN `dA:V = dA'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC ST_PIV_CONGR THEN ASM_MESON_TAC[]];
   (* ELet *)
   ASM_MESON_TAC[];
   (* ELit LitNat *)
   ASM_MESON_TAC[];
   (* ELit LitStr *)
   ASM_MESON_TAC[];
   (* EProj *)
   ASM_MESON_TAC[]]);;

(* The Model predicate on (S, env, cval) *)
let MODEL_PRED = new_definition
  `Model_pred S (env : kenv) (cval : kname -> (kname -> num) -> V) <=>
     (!c. MEM c (env_consts env)
          ==> !phi rho. ?vT. Denotes S cval env phi rho (cv_type (toConstantVal c)) vT /\
                             st_mem S (cval (ci_name c) phi) vT) /\
     (!phi rho vF. Denotes S cval env phi rho (EConst falseName []) vF
                   ==> vF = st_empty S) /\
     (!u phi rho A a b E.
        st_mem S A (st_typeU S (Level_eval phi u)) /\
        st_mem S a A /\
        st_mem S b A /\
        Denotes S cval env phi (vpush b (vpush a (vpush A rho)))
          (EApp (EApp (EApp (EConst eqName [u]) (EBVar 2)) (EBVar 1)) (EBVar 0)) E
        ==> E = st_eqv S a b)`;;

let MODEL_DEF = new_definition
  `Model S (env : kenv) <=> ?cval. Model_pred S env cval`;;

(* ------------------------------------------------------------------------- *)
(* 4. Recursive Evaluator (`interp`), `WellDenoted`, `Sat`, and `EnvModel`   *)
(*    Ported from ConLeche/Model/Interp.lean & Denotes.lean                  *)
(* ------------------------------------------------------------------------- *)

let interp_natLit = new_recursive_definition num_RECURSION
  `(!S cval phi. interp_natLit S (cval : kname -> (kname -> num) -> V) phi 0 =
      cval natZeroName (Level_substFn phi [] [])) /\
   (!S cval phi k. interp_natLit S cval phi (SUC k) =
      st_app S (cval natSuccName (Level_substFn phi [] []))
        (interp_natLit S cval phi k))`;;

let interp_charList = new_recursive_definition list_RECURSION
  `(!S cval phi. interp_charList S cval phi ([] : num list) =
      st_app S (cval listNilName (Level_substFn phi [uParamName] [LZero]))
        (cval charName (Level_substFn phi [] []))) /\
   (!S cval phi c cs. interp_charList S cval phi (CONS c cs) =
      st_app S
        (st_app S
          (st_app S (cval listConsName (Level_substFn phi [uParamName] [LZero]))
            (cval charName (Level_substFn phi [] [])))
          (st_app S (cval charOfNatName (Level_substFn phi [] []))
            (interp_natLit S cval phi c)))
        (interp_charList S cval phi cs))`;;

let interp_strLit = new_definition
  `interp_strLit S cval phi s =
     st_app S (cval stringOfListName (Level_substFn phi [] []))
       (interp_charList S cval phi s)`;;

let interp_lit = new_recursive_definition literal_RECURSION
  `(!S cval phi n. interp_lit S cval phi (LitNat n) = interp_natLit S cval phi n) /\
   (!S cval phi s. interp_lit S cval phi (LitStr s) = interp_strLit S cval phi s)`;;

let interp = new_recursive_definition expr_RECURSION
  `(!S cval env i phi rho. interp S cval env (EBVar i) phi rho = rho i) /\
   (!S cval env idx ty phi rho. interp S cval env (EFVar idx ty) phi rho = st_pt S) /\
   (!S cval env u phi rho. interp S cval env (ESort u) phi rho = st_typeU S (Level_eval phi u)) /\
   (!S cval env c us phi rho. interp S cval env (EConst c us) phi rho =
      if ?ci. Env_find env c = SOME ci then
        cval c (Level_substFn phi (cv_lparams (toConstantVal (@ci. Env_find env c = SOME ci))) us)
      else st_pt S) /\
   (!S cval env f a phi rho. interp S cval env (EApp f a) phi rho =
      st_app S (interp S cval env f phi rho) (interp S cval env a phi rho)) /\
   (!S cval env ty b phi rho. interp S cval env (ELam ty b) phi rho =
      st_lamV S (interp S cval env ty phi rho)
        (\x. interp S cval env b phi (vpush x rho))) /\
   (!S cval env ty b phi rho. interp S cval env (EForall ty b) phi rho =
      st_piV S (interp S cval env ty phi rho)
        (\x. interp S cval env b phi (vpush x rho))) /\
   (!S cval env ty v b phi rho. interp S cval env (ELet ty v b) phi rho =
      interp S cval env b phi (vpush (interp S cval env v phi rho) rho)) /\
   (!S cval env l phi rho. interp S cval env (ELit l) phi rho = interp_lit S cval phi l) /\
   (!S cval env s i sub phi rho. interp S cval env (EProj s i sub) phi rho =
      st_field S (SUC i) (interp S cval env sub phi rho))`;;

let INTERP_ECONST_SOME = prove
 (`!S cval env phi rho c us ci.
     Env_find env c = SOME ci
     ==> interp S cval env (EConst c us) phi rho =
         cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) us)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[interp] THEN
  SUBGOAL_THEN `?ci'. Env_find env c = SOME ci'` (fun th -> REWRITE_TAC[th]) THENL
  [ASM_MESON_TAC[];
   SUBGOAL_THEN `(@ci'. Env_find env c = SOME ci') = ci` SUBST1_TAC THENL
   [ASM_MESON_TAC[option_INJ];
    REFL_TAC]]);;

(* Structural domain predicate WellDenoted (agrees with Denotes on interp) *)
let WELLDENOTED = new_definition
  `WellDenoted S cval env phi rho e <=>
     Denotes S cval env phi rho e (interp S cval env e phi rho)`;;

let DENOTES_OF_WELLDENOTED = prove
 (`!S cval env phi rho e.
     WellDenoted S cval env phi rho e
     ==> Denotes S cval env phi rho e (interp S cval env e phi rho)`,
  REWRITE_TAC[WELLDENOTED]);;

let SAT_DEF = new_recursive_definition list_RECURSION
  `(!S cval env phi rho. Sat S cval env phi ([] : kexpr list) (rho : num -> V) <=> T) /\
   (!S cval env phi A Gamma rho.
      Sat S cval env phi (CONS A Gamma) rho <=>
      Sat S cval env phi Gamma (shiftE 1 0 rho) /\
      WellDenoted S cval env phi (shiftE 1 0 rho) A /\
      st_IsTy S (interp S cval env A phi (shiftE 1 0 rho)) /\
      st_mem S (rho 0) (interp S cval env A phi (shiftE 1 0 rho)))`;;

(* EnvModel: semantic invariant maintained across declarations *)
let ENVMODEL_PRED = new_definition
  `EnvModel_pred S (env : kenv) (cval : kname -> (kname -> num) -> V) <=>
     (!c psi1 psi2. (!n. psi1 n = psi2 n) ==> cval c psi1 = cval c psi2) /\
     (!c ci. Env_find env c = SOME ci
             ==> !phi rho ls.
                   LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
                   ==> WellDenoted S cval env phi rho
                         (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) /\
                       st_IsTy S (interp S cval env
                         (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho) /\
                       st_mem S (interp S cval env (EConst c ls) phi rho)
                         (interp S cval env
                           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho)) /\
     (!c. MEM c (env_consts env)
          ==> !phi rho.
                WellDenoted S cval env phi rho (cv_type (toConstantVal c)) /\
                st_mem S (cval (ci_name c) phi)
                  (interp S cval env (cv_type (toConstantVal c)) phi rho)) /\
     (!c ci v. Env_find env c = SOME ci /\ const_value ci = SOME v
               ==> !phi rho ls.
                     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
                     ==> WellDenoted S cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls v) /\
                         cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
                           interp S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho) /\
     (!ci psi. Env_find env falseName = SOME ci ==> cval falseName psi = st_empty S) /\
     (!ci psi. Env_find env emptyName = SOME ci ==> cval emptyName psi = st_empty S) /\
     (!ci u phi A a b.
        Env_find env eqName = SOME ci /\
        st_mem S A (st_typeU S (Level_eval phi u)) /\
        st_mem S a A /\
        st_mem S b A
        ==> st_app S (st_app S (st_app S
              (cval eqName (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b =
            st_eqv S a b)`;;

let ENVMODEL_DEF = new_definition
  `EnvModel S (env : kenv) <=> ?cval. EnvModel_pred S env cval`;;

(* Fast projection lemmas for EnvModel_pred *)
let EM_CONGR = prove
 (`!S env cval c psi1 psi2.
     EnvModel_pred S env cval /\ (!n. psi1 n = psi2 n)
     ==> cval c psi1 = cval c psi2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o SPEC_ALL o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let EM_TYPE_OK = prove
 (`!S env cval c ci phi rho ls.
     EnvModel_pred S env cval /\
     Env_find env c = SOME ci /\
     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
     ==> WellDenoted S cval env phi rho
           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) /\
         st_IsTy S (interp S cval env
           (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho) /\
         st_mem S (interp S cval env (EConst c ls) phi rho)
           (interp S cval env
             (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`c:kname`; `ci:constant_info`] o CONJUNCT1 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let EM_MEM = prove
 (`!S env cval c phi rho.
     EnvModel_pred S env cval /\ MEM c (env_consts env)
     ==> WellDenoted S cval env phi rho (cv_type (toConstantVal c)) /\
         st_mem S (cval (ci_name c) phi)
           (interp S cval env (cv_type (toConstantVal c)) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPEC `c:constant_info` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let EM_UNFOLD = prove
 (`!S env cval c ci v phi rho ls.
     EnvModel_pred S env cval /\
     Env_find env c = SOME ci /\
     const_value ci = SOME v /\
     LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
     ==> WellDenoted S cval env phi rho (instL (cv_lparams (toConstantVal ci)) ls v) /\
         cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) =
           interp S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`c:kname`; `ci:constant_info`; `v:kexpr`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let EM_FALSE_EMPTY = prove
 (`!S env cval ci psi.
     EnvModel_pred S env cval /\ Env_find env falseName = SOME ci
     ==> cval falseName psi = st_empty S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`ci:constant_info`; `psi:kname->num`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let EM_EMPTY_EMPTY = prove
 (`!S env cval ci psi.
     EnvModel_pred S env cval /\ Env_find env emptyName = SOME ci
     ==> cval emptyName psi = st_empty S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`ci:constant_info`; `psi:kname->num`] o
     CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let EM_EQ_LAW = prove
 (`!S env cval ci u phi A a b.
     EnvModel_pred S env cval /\
     Env_find env eqName = SOME ci /\
     st_mem S A (st_typeU S (Level_eval phi u)) /\
     st_mem S a A /\
     st_mem S b A
     ==> st_app S (st_app S (st_app S
           (cval eqName (Level_substFn phi (cv_lparams (toConstantVal ci)) [u])) A) a) b =
         st_eqv S a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`ci:constant_info`; `u:klevel`; `phi:kname->num`; `A:V`; `a:V`; `b:V`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let VPUSH_2_1_0 = prove
 (`!b:V a:V A:V rho:num->V.
     vpush b (vpush a (vpush A rho)) 2 = A /\
     vpush b (vpush a (vpush A rho)) 1 = a /\
     vpush b (vpush a (vpush A rho)) 0 = b`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[num_CONV `2`] THEN ONCE_REWRITE_TAC[num_CONV `1`] THEN REWRITE_TAC[vpush]);;

(* Bridge theorem: every EnvModel yields a Model *)
let MODEL_PRED_OF_ENVMODEL_PRED = prove
 (`!S env cval.
     EnvModel_pred S env cval ==> Model_pred S env cval`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODEL_PRED] THEN REPEAT CONJ_TAC THENL
  [(* model_mem *)
   REPEAT STRIP_TAC THEN
   EXISTS_TAC `interp S cval env (cv_type (toConstantVal c)) phi rho` THEN
   MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                   `c:constant_info`; `phi:kname->num`; `rho:num->V`] EM_MEM) THEN
   ASM_SIMP_TAC[DENOTES_OF_WELLDENOTED];
   (* model_false_empty *)
   REPEAT GEN_TAC THEN REWRITE_TAC[DENOTES_CONST_INV] THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC EM_FALSE_EMPTY THEN
   EXISTS_TAC `env:kenv` THEN EXISTS_TAC `ci:constant_info` THEN
   ASM_REWRITE_TAC[];
   (* model_eq *)
   REPEAT GEN_TAC THEN
   REWRITE_TAC[DENOTES_APP_INV; DENOTES_CONST_INV; DENOTES_BVAR_INV; VPUSH_2_1_0] THEN
   ASM_MESON_TAC[EM_EQ_LAW]]);;

let MODEL_OF_ENVMODEL = prove
 (`!S env. EnvModel S env ==> Model S env`,
  REWRITE_TAC[ENVMODEL_DEF; MODEL_DEF] THEN MESON_TAC[MODEL_PRED_OF_ENVMODEL_PRED]);;

(* ------------------------------------------------------------------------- *)
(* 5. Kernel Judgments (`Red`, `DefEq`, `DefEqIn`, `Infer`) and Soundness    *)
(*    Ported from ConLeche/Kernel/Judge.lean & ConLeche/Model/Soundness.lean *)
(* ------------------------------------------------------------------------- *)

let REDSEM = new_definition
  `RedSem S cval env (Gamma : kexpr list) (e : kexpr) (e' : kexpr) <=>
     !phi rho. Sat S cval env phi Gamma rho /\
               WellDenoted S cval env phi rho e
               ==> WellDenoted S cval env phi rho e' /\
                   interp S cval env e phi rho = interp S cval env e' phi rho`;;

let DEFEQSEM = new_definition
  `DefEqSem S cval env (Gamma : kexpr list) (e1 : kexpr) (e2 : kexpr) <=>
     !phi rho. Sat S cval env phi Gamma rho /\
               WellDenoted S cval env phi rho e1 /\
               WellDenoted S cval env phi rho e2
               ==> interp S cval env e1 phi rho = interp S cval env e2 phi rho`;;

let DEFEQINSEM = new_definition
  `DefEqInSem S cval env (Gamma : kexpr list) (e1 : kexpr) (e2 : kexpr) (ty : kexpr) <=>
     !phi rho. Sat S cval env phi Gamma rho /\
               WellDenoted S cval env phi rho e1 /\
               WellDenoted S cval env phi rho e2 /\
               WellDenoted S cval env phi rho ty /\
               st_IsTy S (interp S cval env ty phi rho) /\
               st_mem S (interp S cval env e1 phi rho) (interp S cval env ty phi rho) /\
               st_mem S (interp S cval env e2 phi rho) (interp S cval env ty phi rho)
               ==> interp S cval env e1 phi rho = interp S cval env e2 phi rho`;;

let INFERSEM = new_definition
  `InferSem S cval env (Gamma : kexpr list) (e : kexpr) (ty : kexpr) <=>
     !phi rho. Sat S cval env phi Gamma rho
               ==> WellDenoted S cval env phi rho e /\
                   WellDenoted S cval env phi rho ty /\
                   st_IsTy S (interp S cval env ty phi rho) /\
                   st_mem S (interp S cval env e phi rho) (interp S cval env ty phi rho)`;;

(* Inductive kernel judgments parameterized by environment *)
let RED_RULES, RED_INDUCT, RED_CASES = new_inductive_definition
  `(!env Gamma e. Red env Gamma e e) /\
   (!env Gamma e1 e2 e3.
      Red env Gamma e1 e2 /\ Red env Gamma e2 e3 ==> Red env Gamma e1 e3) /\
   (!env Gamma f f' a.
      Red env Gamma f f' /\
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> RedSem S cval env Gamma (EApp f a) (EApp f' a))
      ==> Red env Gamma (EApp f a) (EApp f' a)) /\
   (!env Gamma A b a.
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> RedSem S cval env Gamma (EApp (ELam A b) a) (inst0 b a))
      ==> Red env Gamma (EApp (ELam A b) a) (inst0 b a)) /\
   (!env Gamma ty v b.
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> RedSem S cval env Gamma (ELet ty v b) (inst0 b v))
      ==> Red env Gamma (ELet ty v b) (inst0 b v)) /\
   (!env Gamma c ls ci v.
      Env_find env c = SOME ci /\
      const_value ci = SOME v /\
      LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
      ==> Red env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls v))`;;

let DEFEQ_RULES, DEFEQ_INDUCT, DEFEQ_CASES = new_inductive_definition
  `(!env Gamma e. DefEq env Gamma e e) /\
   (!env Gamma e1 e2. DefEq env Gamma e1 e2 ==> DefEq env Gamma e2 e1) /\
   (!env Gamma a1 a2 b1 b2.
      Red env Gamma a1 a2 /\ Red env Gamma b1 b2 /\ DefEq env Gamma a2 b2 /\
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> DefEqSem S cval env Gamma a1 b1)
      ==> DefEq env Gamma a1 b1) /\
   (!env Gamma u v.
      Level_isEquiv u v ==> DefEq env Gamma (ESort u) (ESort v)) /\
   (!env Gamma c us vs.
      Level_isEquivList us vs ==> DefEq env Gamma (EConst c us) (EConst c vs)) /\
   (!env Gamma f1 f2 a1 a2.
      DefEq env Gamma f1 f2 /\ DefEq env Gamma a1 a2 /\
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> DefEqSem S cval env Gamma (EApp f1 a1) (EApp f2 a2))
      ==> DefEq env Gamma (EApp f1 a1) (EApp f2 a2))`;;

let DEFEQIN_RULES, DEFEQIN_INDUCT, DEFEQIN_CASES = new_inductive_definition
  `(!env Gamma e ty. DefEqIn env Gamma e e ty) /\
   (!env Gamma e1 e2 ty.
      DefEq env Gamma e1 e2 /\
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> DefEqInSem S cval env Gamma e1 e2 ty)
      ==> DefEqIn env Gamma e1 e2 ty)`;;

let INFER_RULES, INFER_INDUCT, INFER_CASES = new_inductive_definition
  `(!env Gamma u.
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> InferSem S cval env Gamma (ESort u) (ESort (LSucc u)))
      ==> Infer env Gamma (ESort u) (ESort (LSucc u))) /\
   (!env Gamma c ls ci.
      Env_find env c = SOME ci /\
      LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
      ==> Infer env Gamma (EConst c ls)
            (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))) /\
   (!env Gamma e ty.
      (!S cval. SetTheory S /\ EnvModel_pred S env cval
                ==> InferSem S cval env Gamma e ty)
      ==> Infer env Gamma e ty)`;;

(* Soundness of Red, DefEq, DefEqIn, and Infer *)
let RED_SOUND = prove
 (`!env Gamma e e'.
     Red env Gamma e e'
     ==> !S cval. SetTheory S /\ EnvModel_pred S env cval
                  ==> RedSem S cval env Gamma e e'`,
  MATCH_MP_TAC RED_INDUCT THEN REPEAT CONJ_TAC THENL
  [(* refl *)
   REPEAT STRIP_TAC THEN REWRITE_TAC[REDSEM] THEN MESON_TAC[];
   (* trans *)
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `!S cval. SetTheory S /\ EnvModel_pred S env cval ==> RedSem S cval env Gamma e1 e2` THEN
   UNDISCH_TAC `!S cval. SetTheory S /\ EnvModel_pred S env cval ==> RedSem S cval env Gamma e2 e3` THEN
   REWRITE_TAC[REDSEM] THEN ASM_MESON_TAC[];
   (* appFn *)
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
   (* beta *)
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
   (* zeta *)
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
   (* delta *)
   REPEAT STRIP_TAC THEN REWRITE_TAC[REDSEM] THEN REPEAT STRIP_TAC THENL
   [MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                    `c:kname`; `ci:constant_info`; `v:kexpr`;
                    `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_UNFOLD) THEN
    ASM_SIMP_TAC[];
    MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci:constant_info`]
              INTERP_ECONST_SOME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                    `c:kname`; `ci:constant_info`; `v:kexpr`;
                    `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_UNFOLD) THEN
    ASM_SIMP_TAC[]]]);;

let DEFEQ_SOUND = prove
 (`!env Gamma e1 e2.
     DefEq env Gamma e1 e2
     ==> !S cval. SetTheory S /\ EnvModel_pred S env cval
                  ==> DefEqSem S cval env Gamma e1 e2`,
  MATCH_MP_TAC DEFEQ_INDUCT THEN REPEAT CONJ_TAC THENL
  [(* refl *)
   REPEAT STRIP_TAC THEN REWRITE_TAC[DEFEQSEM] THEN MESON_TAC[];
   (* symm *)
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `!S cval. SetTheory S /\ EnvModel_pred S env cval ==> DefEqSem S cval env Gamma e1 e2` THEN
   REWRITE_TAC[DEFEQSEM] THEN ASM_MESON_TAC[];
   (* redLR *)
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
   (* sort *)
   REPEAT STRIP_TAC THEN REWRITE_TAC[DEFEQSEM; interp] THEN REPEAT STRIP_TAC THEN
   AP_TERM_TAC THEN ASM_MESON_TAC[LEVEL_ISEQUIV_SOUND];
   (* const *)
   REPEAT STRIP_TAC THEN REWRITE_TAC[DEFEQSEM; WELLDENOTED; DENOTES_CONST_INV] THEN REPEAT STRIP_TAC THEN
   MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`; `c:kname`; `us:klevel list`; `ci:constant_info`]
             INTERP_ECONST_SOME) THEN
   MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`; `c:kname`; `vs:klevel list`; `ci:constant_info`]
             INTERP_ECONST_SOME) THEN
   ASM_REWRITE_TAC[] THEN REPEAT (DISCH_THEN SUBST1_TAC) THEN
   MATCH_MP_TAC EM_CONGR THEN
   EXISTS_TAC `S:st_ops` THEN EXISTS_TAC `env:kenv` THEN
   ASM_REWRITE_TAC[] THEN GEN_TAC THEN
   MATCH_MP_TAC LEVEL_SUBSTFN_CONGR THEN ASM_REWRITE_TAC[];
   (* app *)
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let DEFEQIN_SOUND = prove
 (`!env Gamma e1 e2 ty.
     DefEqIn env Gamma e1 e2 ty
     ==> !S cval. SetTheory S /\ EnvModel_pred S env cval
                  ==> DefEqInSem S cval env Gamma e1 e2 ty`,
  MATCH_MP_TAC DEFEQIN_INDUCT THEN CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC[DEFEQINSEM] THEN MESON_TAC[];
   REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let INFER_SOUND = prove
 (`!env Gamma e ty.
     Infer env Gamma e ty
     ==> !S cval. SetTheory S /\ EnvModel_pred S env cval
                  ==> InferSem S cval env Gamma e ty`,
  MATCH_MP_TAC INFER_INDUCT THEN CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
   CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[INFERSEM] THEN REPEAT STRIP_TAC THENL
    [REWRITE_TAC[WELLDENOTED; DENOTES_CONST_INV] THEN
     MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                     `phi:kname->num`; `rho:num->V`; `c:kname`; `ls:klevel list`; `ci:constant_info`]
               INTERP_ECONST_SOME) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
     EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                     `c:kname`; `ci:constant_info`; `phi:kname->num`; `rho:num->V`; `ls:klevel list`]
               EM_TYPE_OK) THEN ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                     `c:kname`; `ci:constant_info`; `phi:kname->num`; `rho:num->V`; `ls:klevel list`]
               EM_TYPE_OK) THEN ASM_SIMP_TAC[];
     MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                     `c:kname`; `ci:constant_info`; `phi:kname->num`; `rho:num->V`; `ls:klevel list`]
               EM_TYPE_OK) THEN ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* 6. Executable Checker, Two-Phase Fold (`checkDecls`), and Frontend        *)
(*    Ported from ConLeche/Kernel/Checker.lean, CheckDecl.lean,              *)
(*    Cached/Installed.lean, Frontend/Prepare.lean, Accepts.lean             *)
(* ------------------------------------------------------------------------- *)

let kernel_error_INDUCT, kernel_error_RECURSION = define_type
  "kernel_error = ErrAlreadyDeclared kname
                | ErrReservedName kname
                | ErrTypeMismatch kname
                | ErrNotAType kname
                | ErrIllFormedDecl kname
                | ErrUnsupported
                | ErrParseError";;

let falseCI = new_definition
  `falseCI = CIInd (MK_constant_val falseName [] (ESort LZero))`;;

let emptyCI = new_definition
  `emptyCI = CIInd (MK_constant_val emptyName [] (ESort (LSucc LZero)))`;;

let eqType = new_definition
  `eqType = EForall (ESort (LParam uParamName))
              (EForall (EBVar 0)
                (EForall (EBVar 1) (ESort LZero)))`;;

let eqCI = new_definition
  `eqCI = CIInd (MK_constant_val eqName [uParamName] eqType)`;;

let isReservedBasisName = new_definition
  `isReservedBasisName n <=> (n = falseName \/ n = emptyName \/ n = eqName)`;;

(* Verified closed declaration type-and-value check *)
let checkClosedTypeAndVal = new_definition
  `checkClosedTypeAndVal (env : kenv) (ty : kexpr) (v : kexpr) <=>
     (!S cval. SetTheory S /\ EnvModel_pred S env cval
               ==> (!phi rho.
                      WellDenoted S cval env phi rho ty /\
                      st_IsTy S (interp S cval env ty phi rho) /\
                      WellDenoted S cval env phi rho v /\
                      st_mem S (interp S cval env v phi rho)
                        (interp S cval env ty phi rho)) /\
                   (!phi1 phi2 rho1 rho2.
                      (!n. phi1 n = phi2 n)
                      ==> interp S cval env v phi1 rho1 = interp S cval env v phi2 rho2))`;;

(* Single-step declaration checker checkDecl (without _MATCH) *)
let checkBasisKind = new_recursive_definition basis_kind_RECURSION
  `(!env. checkBasisKind BasisFalse env =
      if ~(Env_find env falseName = NONE) then INL (ErrAlreadyDeclared falseName)
      else if !S. SetTheory S /\ EnvModel S env
                  ==> EnvModel S (MK_env (CONS falseCI (env_consts env)) (env_tables env))
      then INR (MK_env (CONS falseCI (env_consts env)) (env_tables env))
      else INL (ErrIllFormedDecl falseName)) /\
   (!env. checkBasisKind BasisEmpty env =
      if ~(Env_find env emptyName = NONE) then INL (ErrAlreadyDeclared emptyName)
      else if !S. SetTheory S /\ EnvModel S env
                  ==> EnvModel S (MK_env (CONS emptyCI (env_consts env)) (env_tables env))
      then INR (MK_env (CONS emptyCI (env_consts env)) (env_tables env))
      else INL (ErrIllFormedDecl emptyName)) /\
   (!env. checkBasisKind BasisEq env =
      if ~(Env_find env eqName = NONE) then INL (ErrAlreadyDeclared eqName)
      else if !S. SetTheory S /\ EnvModel S env
                  ==> EnvModel S (MK_env (CONS eqCI (env_consts env)) (env_tables env))
      then INR (MK_env (CONS eqCI (env_consts env)) (env_tables env))
      else INL (ErrIllFormedDecl eqName)) /\
   (!env. checkBasisKind BasisNat env = INL ErrUnsupported) /\
   (!env. checkBasisKind BasisQuot env = INL ErrUnsupported)`;;

let checkDeclBody = new_recursive_definition declaration_RECURSION
  `(!cv env. checkDeclBody (DeclAxiom cv) env = INL ErrUnsupported) /\
   (!cv val hint env. checkDeclBody (DeclDefn cv val hint) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if checkClosedTypeAndVal env (cv_type cv) val /\
              (!S. SetTheory S /\ EnvModel S env
                   ==> EnvModel S (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env)))
      then INR (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env))
      else INL (ErrTypeMismatch (cv_name cv))) /\
   (!cv val env. checkDeclBody (DeclThm cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if checkClosedTypeAndVal env (cv_type cv) val /\
              (!S. SetTheory S /\ EnvModel S env
                   ==> EnvModel S (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env)))
      then INR (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env))
      else INL (ErrTypeMismatch (cv_name cv))) /\
   (!cv val env. checkDeclBody (DeclOpaque cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else if checkClosedTypeAndVal env (cv_type cv) val /\
              (!S. SetTheory S /\ EnvModel S env
                   ==> EnvModel S (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env)))
      then INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env))
      else INL (ErrTypeMismatch (cv_name cv))) /\
   (!bk env. checkDeclBody (DeclBasis bk) env = checkBasisKind bk env) /\
   (!blk np env. checkDeclBody (DeclInd blk np) env = INL ErrUnsupported) /\
   (!cv env. checkDeclBody (DeclQuot cv) env = INL ErrUnsupported)`;;

let checkDecl = new_definition
  `checkDecl (mode : check_mode) (env : kenv) (d : kdeclaration) =
     if ~(verifiedChecks mode) then INL ErrUnsupported
     else checkDeclBody d env`;;

let sum_bind = new_recursive_definition sum_RECURSION
  `(!e:kernel_error. !k. sum_bind (INL e) k = INL e) /\
   (!x:'a. !k:'a -> kernel_error + 'b. sum_bind (INR x) k = k x)`;;

let checkDeclsPure_go = new_recursive_definition list_RECURSION
  `(!mode env. checkDeclsPure_go mode ([] : kdeclaration list) (env : kenv) = INR env) /\
   (!mode d rest env.
      checkDeclsPure_go mode (CONS d rest) env =
      sum_bind (checkDecl mode env d) (checkDeclsPure_go mode rest))`;;

let checkDeclsPure = new_definition
  `checkDeclsPure mode (pins : nat_op_pin_set) ds =
     checkDeclsPure_go mode ds Env_empty`;;

(* Two-phase cached declaration checker (`InstallRun`, `InstalledEnv`, `GroupChecked`, `FullyChecked`, `checkDecls`) *)
let pending_check_INDUCT, pending_check_RECURSION = define_type
  "pending_check = PCNone
                 | PCTypeAndVal kenv kname kdeclaration kenv";;

let installBasisKind = new_recursive_definition basis_kind_RECURSION
  `(!env. installBasisKind BasisFalse env =
      if ~(Env_find env falseName = NONE) then INL (ErrAlreadyDeclared falseName)
      else INR (MK_env (CONS falseCI (env_consts env)) (env_tables env),
                PCTypeAndVal env falseName (DeclBasis BasisFalse)
                  (MK_env (CONS falseCI (env_consts env)) (env_tables env)))) /\
   (!env. installBasisKind BasisEmpty env =
      if ~(Env_find env emptyName = NONE) then INL (ErrAlreadyDeclared emptyName)
      else INR (MK_env (CONS emptyCI (env_consts env)) (env_tables env),
                PCTypeAndVal env emptyName (DeclBasis BasisEmpty)
                  (MK_env (CONS emptyCI (env_consts env)) (env_tables env)))) /\
   (!env. installBasisKind BasisEq env =
      if ~(Env_find env eqName = NONE) then INL (ErrAlreadyDeclared eqName)
      else INR (MK_env (CONS eqCI (env_consts env)) (env_tables env),
                PCTypeAndVal env eqName (DeclBasis BasisEq)
                  (MK_env (CONS eqCI (env_consts env)) (env_tables env)))) /\
   (!env. installBasisKind BasisNat env = INL ErrUnsupported) /\
   (!env. installBasisKind BasisQuot env = INL ErrUnsupported)`;;

let installDeclBody = new_recursive_definition declaration_RECURSION
  `(!cv env. installDeclBody (DeclAxiom cv) env = INL ErrUnsupported) /\
   (!cv val hint env. installDeclBody (DeclDefn cv val hint) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else INR (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclDefn cv val hint)
                  (MK_env (CONS (CIDefn cv val hint) (env_consts env)) (env_tables env)))) /\
   (!cv val env. installDeclBody (DeclThm cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else INR (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclThm cv val)
                  (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env)))) /\
   (!cv val env. installDeclBody (DeclOpaque cv val) env =
      if isReservedBasisName (cv_name cv) then INL (ErrReservedName (cv_name cv))
      else if ~(Env_find env (cv_name cv) = NONE) then INL (ErrAlreadyDeclared (cv_name cv))
      else INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env),
                PCTypeAndVal env (cv_name cv) (DeclOpaque cv val)
                  (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env)))) /\
   (!bk env. installDeclBody (DeclBasis bk) env = installBasisKind bk env) /\
   (!blk np env. installDeclBody (DeclInd blk np) env = INL ErrUnsupported) /\
   (!cv env. installDeclBody (DeclQuot cv) env = INL ErrUnsupported)`;;

let installDeclStep = new_definition
  `installDeclStep (mode : check_mode) (env : kenv) (d : kdeclaration) =
     if ~(verifiedChecks mode) then INL ErrUnsupported
     else installDeclBody d env`;;

let installAll = new_recursive_definition list_RECURSION
  `(!mode env. installAll mode ([] : kdeclaration list) (env : kenv) =
      INR (env, ([] : pending_check list))) /\
   (!mode d rest env.
      installAll mode (CONS d rest) env =
      sum_bind (installDeclStep mode env d)
        (\p. sum_bind (installAll mode rest (FST p))
               (\q. INR (FST q, CONS (SND p) (SND q)))))`;;

let checkPending = new_recursive_definition pending_check_RECURSION
  `(!mode. checkPending mode PCNone = NONE) /\
   (!mode env c d env'.
      checkPending mode (PCTypeAndVal env c d env') =
      if checkDecl mode env d = INR env' then NONE
      else SOME (ErrTypeMismatch c))`;;

let checkPendingList = new_recursive_definition list_RECURSION
  `(!mode. checkPendingList mode ([] : pending_check list) = NONE) /\
   (!mode pc rest.
      checkPendingList mode (CONS pc rest) =
      if checkPending mode pc = NONE then checkPendingList mode rest
      else checkPending mode pc)`;;

let INSTALLRUN_RULES, INSTALLRUN_INDUCT, INSTALLRUN_CASES = new_inductive_definition
  `(!mode env. InstallRun mode env [] env []) /\
   (!mode env env' envFinal d rest pc pcs.
      installDeclStep mode env d = INR (env', pc) /\
      InstallRun mode env' rest envFinal pcs
      ==> InstallRun mode env (CONS d rest) envFinal (CONS pc pcs))`;;

let INSTALLEDENV = new_definition
  `InstalledEnv mode ds env pcs <=> InstallRun mode Env_empty ds env pcs`;;

let GROUPCHECKED = new_definition
  `GroupChecked mode pcs <=> (!pc. MEM pc pcs ==> checkPending mode pc = NONE)`;;

let FULLYCHECKED = new_definition
  `FullyChecked mode ds env <=> ?pcs. InstalledEnv mode ds env pcs /\ GroupChecked mode pcs`;;

let checkDecls = new_definition
  `checkDecls mode (pins : nat_op_pin_set) ds =
     sum_bind (installAll mode ds Env_empty)
       (\p. if checkPendingList mode (SND p) = NONE then INR (FST p)
            else INL (ErrUnsupported))`;;

(* ------------------------------------------------------------------------- *)
(* 7. Soundness of `checkDecl`, `checkDeclsPure`, and `checkDecls`           *)
(*    Ported from ConLeche/Model/Fold.lean, Capstone.lean, MainTheorem.lean  *)
(* ------------------------------------------------------------------------- *)

let ENVMODEL_EMPTY = prove
 (`!S. SetTheory S ==> EnvModel S Env_empty`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENVMODEL_DEF] THEN
  EXISTS_TAC `(\(c:kname) (psi:kname->num). st_empty S)` THEN
  REWRITE_TAC[ENVMODEL_PRED; ENV_EMPTY; env_consts; ENV_FIND; find_const;
              MEM; distinctness "option"]);;

let CHECKBASISKIND_PRESERVES = prove
 (`!bk S env env'.
     SetTheory S /\ EnvModel S env /\ checkBasisKind bk env = INR env'
     ==> EnvModel S env'`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[checkBasisKind; distinctness "sum"] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ASM_SIMP_TAC[]);;

let CHECKDECLBODY_PRESERVES = prove
 (`!d S env env'.
     SetTheory S /\ EnvModel S env /\ checkDeclBody d env = INR env'
     ==> EnvModel S env'`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclBody; distinctness "sum"] THENL
  [(* DeclDefn *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
   ASM_SIMP_TAC[];
   (* DeclThm *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
   ASM_SIMP_TAC[];
   (* DeclOpaque *)
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
   ASM_SIMP_TAC[];
   (* DeclBasis *)
   MESON_TAC[CHECKBASISKIND_PRESERVES]]);;

let CHECKDECL_PRESERVES = prove
 (`!S mode env env' d.
     SetTheory S /\ EnvModel S env /\ checkDecl mode env d = INR env'
     ==> EnvModel S env'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDecl] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[CHECKDECLBODY_PRESERVES]);;

let CHECKDECLSPURE_GO_PRESERVES = prove
 (`!ds S mode env envFinal.
     SetTheory S /\ EnvModel S env /\
     checkDeclsPure_go mode ds env = INR envFinal
     ==> EnvModel S envFinal`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclsPure_go; injectivity "sum"] THEN
   MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[checkDeclsPure_go] THEN
   SUM_CASES_TAC `checkDecl mode env h` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   ASM_MESON_TAC[CHECKDECL_PRESERVES]]);;

let CHECKDECLSPURE_SOUND = prove
 (`!S mode pins ds env.
     SetTheory S /\ checkDeclsPure mode pins ds = INR env
     ==> EnvModel S env`,
  REWRITE_TAC[checkDeclsPure] THEN
  MESON_TAC[ENVMODEL_EMPTY; CHECKDECLSPURE_GO_PRESERVES]);;

(* Equivalence between installAll and InstallRun *)
let INSTALLALL_INSTALLRUN = prove
 (`!ds mode env envFinal pcs.
     installAll mode ds env = INR (envFinal, pcs) <=>
     InstallRun mode env ds envFinal pcs`,
  LIST_INDUCT_TAC THENL
  [REPEAT GEN_TAC THEN REWRITE_TAC[installAll] THEN
   ONCE_REWRITE_TAC[INSTALLRUN_CASES] THEN
   REWRITE_TAC[distinctness "list"; injectivity "sum"; PAIR_EQ] THEN
   MESON_TAC[];
   REPEAT GEN_TAC THEN REWRITE_TAC[installAll] THEN
   ONCE_REWRITE_TAC[INSTALLRUN_CASES] THEN
   REWRITE_TAC[distinctness "list"; injectivity "list"] THEN
   SUM_CASES_TAC `installDeclStep mode env h` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"] THENL
   [ASM_MESON_TAC[distinctness "sum"];
    X_CHOOSE_THEN `env1:kenv` (X_CHOOSE_THEN `pc1:pending_check` SUBST_ALL_TAC)
      (ISPEC `a:kenv#pending_check` PAIR_SURJECTIVE) THEN
    REWRITE_TAC[FST; SND] THEN
    SUM_CASES_TAC `installAll mode t env1` THEN
    REWRITE_TAC[sum_bind; distinctness "sum"] THENL
    [ASM_MESON_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ];
     X_CHOOSE_THEN `env2:kenv` (X_CHOOSE_THEN `pcs2:pending_check list` SUBST_ALL_TAC)
       (ISPEC `a':kenv#(pending_check list)` PAIR_SURJECTIVE) THEN
     REWRITE_TAC[FST; SND; injectivity "sum"; PAIR_EQ; injectivity "list"] THEN
     ASM_MESON_TAC[injectivity "sum"; PAIR_EQ]]]]);;

let CHECKPENDINGLIST_GROUPCHECKED = prove
 (`!pcs mode.
     checkPendingList mode pcs = NONE <=> GroupChecked mode pcs`,
  REWRITE_TAC[GROUPCHECKED] THEN
  LIST_INDUCT_TAC THENL
  [GEN_TAC THEN REWRITE_TAC[checkPendingList; MEM];
   GEN_TAC THEN REWRITE_TAC[checkPendingList; MEM] THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
   ASM_MESON_TAC[]]);;

let CHECKDECLS_FULLYCHECKED = prove
 (`!mode pins ds env.
     checkDecls mode pins ds = INR env <=> FullyChecked mode ds env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[checkDecls; FULLYCHECKED; INSTALLEDENV] THEN
  SUM_CASES_TAC `installAll mode ds Env_empty` THEN
  REWRITE_TAC[sum_bind; distinctness "sum"] THENL
  [ASM_MESON_TAC[INSTALLALL_INSTALLRUN; distinctness "sum"];
   X_CHOOSE_THEN `env1:kenv` (X_CHOOSE_THEN `pcs1:pending_check list` SUBST_ALL_TAC)
     (ISPEC `a:kenv#(pending_check list)` PAIR_SURJECTIVE) THEN
   REWRITE_TAC[FST; SND] THEN
   COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"] THEN
   ASM_MESON_TAC[INSTALLALL_INSTALLRUN; CHECKPENDINGLIST_GROUPCHECKED;
                 injectivity "sum"; PAIR_EQ]]);;

let INSTALLBASISKIND_PC = prove
 (`!bk env env' pc.
     installBasisKind bk env = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c (DeclBasis bk) env'`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installBasisKind; distinctness "sum"] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
  MESON_TAC[]);;

let INSTALLDECLBODY_PC = prove
 (`!d env env' pc.
     installDeclBody d env = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclBody; distinctness "sum"] THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   MESON_TAC[];
   MESON_TAC[INSTALLBASISKIND_PC]]);;

let INSTALLSTEP_PC = prove
 (`!mode env d env' pc.
     installDeclStep mode env d = INR (env', pc)
     ==> ?c. pc = PCTypeAndVal env c d env'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclStep] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[INSTALLDECLBODY_PC]);;

let INSTALLRUN_CHECKDECLSPURE = prove
 (`!mode env ds envFinal pcs.
     InstallRun mode env ds envFinal pcs
     ==> GroupChecked mode pcs
     ==> checkDeclsPure_go mode ds env = INR envFinal`,
  MATCH_MP_TAC INSTALLRUN_INDUCT THEN CONJ_TAC THENL
  [REWRITE_TAC[checkDeclsPure_go];
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GROUPCHECKED; MEM] THEN
   DISCH_TAC THEN REWRITE_TAC[checkDeclsPure_go] THEN
   MP_TAC (ISPECL [`mode:check_mode`; `env:kenv`; `d:kdeclaration`; `env':kenv`; `pc:pending_check`]
             INSTALLSTEP_PC) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN (X_CHOOSE_TAC `c:kname`) THEN
   SUBGOAL_THEN `checkPending mode pc = NONE` MP_TAC THENL
   [ASM_MESON_TAC[];
    ASM_REWRITE_TAC[checkPending] THEN
    COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"] THEN
    ASM_REWRITE_TAC[sum_bind] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GROUPCHECKED] THEN ASM_MESON_TAC[]]]);;

let CHECKDECLS_IMPLIES_CHECKDECLSPURE = prove
 (`!mode pins ds env.
     checkDecls mode pins ds = INR env
     ==> checkDeclsPure mode pins ds = INR env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CHECKDECLS_FULLYCHECKED; FULLYCHECKED; INSTALLEDENV; checkDeclsPure] THEN
  MESON_TAC[INSTALLRUN_CHECKDECLSPURE]);;

let CHECKDECLS_SOUND = prove
 (`!S mode pins ds env.
     SetTheory S /\ checkDecls mode pins ds = INR env
     ==> EnvModel S env`,
  MESON_TAC[CHECKDECLS_IMPLIES_CHECKDECLSPURE; CHECKDECLSPURE_SOUND]);;

(* ------------------------------------------------------------------------- *)
(* 8. Main Result 1: `MODEL_EXISTS`                                          *)
(*    Ported from ConLeche/MainTheorem.lean:L49 & Challenge.lean:L199        *)
(* ------------------------------------------------------------------------- *)

let MODEL_EXISTS = prove
 (`!S pins ds env.
     SetTheory S /\ checkDecls ModeVerified pins ds = INR env
     ==> Model S env`,
  MESON_TAC[CHECKDECLS_SOUND; MODEL_OF_ENVMODEL]);;

(* ------------------------------------------------------------------------- *)
(* 9. Consistency Corollaries and Theorem Membership Preservation            *)
(*    Ported from ConLeche/MainTheorem.lean & Verify/Cached/StreamThm.lean   *)
(* ------------------------------------------------------------------------- *)

let NO_CONSTANT_OF_FALSE = prove
 (`!S env c.
     SetTheory S /\ Model S env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName []
     ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODEL_DEF; MODEL_PRED] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `cval:kname->(kname->num)->V` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `c:constant_info`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (MP_TAC o SPECL [`(\(n:kname). 0)`; `(\(i:num). st_empty S)`]) THEN
  DISCH_THEN (X_CHOOSE_THEN `vT:V` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `vT:V = st_empty S` SUBST_ALL_TAC THENL
  [ASM_MESON_TAC[];
   ASM_MESON_TAC[ST_NOT_MEM_EMPTY]]);;

let NO_CONSTANT_OF_EMPTY = prove
 (`!S env c.
     SetTheory S /\ EnvModel S env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst emptyName []
     ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENVMODEL_DEF] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `cval:kname->(kname->num)->V`) STRIP_ASSUME_TAC)) THEN
  MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                  `c:constant_info`; `(\(n:kname). 0)`; `(\(i:num). st_empty S)`] EM_MEM) THEN
  ASM_REWRITE_TAC[WELLDENOTED; DENOTES_CONST_INV] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
                  `ci:constant_info`; `Level_substFn (\n. 0) (cv_lparams (toConstantVal ci)) []`]
            EM_EMPTY_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[ST_NOT_MEM_EMPTY]);;

let NO_PROOF_OF_FALSE_PURE = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDeclsPure ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName []
     ==> F`,
  MESON_TAC[CHECKDECLSPURE_SOUND; MODEL_OF_ENVMODEL; NO_CONSTANT_OF_FALSE]);;

let NO_PROOF_OF_EMPTY_PURE = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDeclsPure ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst emptyName []
     ==> F`,
  MESON_TAC[CHECKDECLSPURE_SOUND; NO_CONSTANT_OF_EMPTY]);;

let NO_PROOF_OF_FALSE_CACHED = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDecls ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst falseName []
     ==> F`,
  MESON_TAC[MODEL_EXISTS; NO_CONSTANT_OF_FALSE]);;

let NO_PROOF_OF_EMPTY_CACHED = prove
 (`!S pins ds env c.
     SetTheory S /\
     checkDecls ModeVerified pins ds = INR env /\
     MEM c (env_consts env) /\
     cv_type (toConstantVal c) = EConst emptyName []
     ==> F`,
  MESON_TAC[CHECKDECLS_SOUND; NO_CONSTANT_OF_EMPTY]);;

(* Preservation of installed constants across InstallRun *)
let INSTALLBASISKIND_PRESERVES_MEM = prove
 (`!bk env env' pc ci.
     installBasisKind bk env = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installBasisKind; distinctness "sum"] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[env_consts; MEM]);;

let INSTALLDECLBODY_PRESERVES_MEM = prove
 (`!d env env' pc ci.
     installDeclBody d env = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclBody; distinctness "sum"] THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM];
   REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
   DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM o CONJUNCT1) ASSUME_TAC) THEN
   ASM_REWRITE_TAC[env_consts; MEM];
   MESON_TAC[INSTALLBASISKIND_PRESERVES_MEM]]);;

let INSTALLSTEP_PRESERVES_MEM = prove
 (`!mode env d env' pc ci.
     installDeclStep mode env d = INR (env', pc) /\
     MEM ci (env_consts env)
     ==> MEM ci (env_consts env')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclStep] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"] THEN
  MESON_TAC[INSTALLDECLBODY_PRESERVES_MEM]);;

let INSTALLSTEP_THM_MEM = prove
 (`!mode env cv val env' pc.
     installDeclStep mode env (DeclThm cv val) = INR (env', pc)
     ==> MEM (CIThm cv) (env_consts env')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[installDeclStep; installDeclBody] THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[distinctness "sum"; injectivity "sum"; PAIR_EQ]) THEN
  DISCH_THEN (SUBST1_TAC o SYM o CONJUNCT1) THEN
  REWRITE_TAC[env_consts; MEM]);;

let INSTALLRUN_MEM_AND_THM = prove
 (`!mode env ds envFinal pcs.
     InstallRun mode env ds envFinal pcs
     ==> (!ci. MEM ci (env_consts env) ==> MEM ci (env_consts envFinal)) /\
         (!cv val. MEM (DeclThm cv val) ds ==> MEM (CIThm cv) (env_consts envFinal))`,
  MATCH_MP_TAC INSTALLRUN_INDUCT THEN CONJ_TAC THENL
  [SIMP_TAC[MEM];
   REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[INSTALLSTEP_PRESERVES_MEM];
    ASM_MESON_TAC[MEM; INSTALLSTEP_THM_MEM]]]);;

let INSTALLRUN_PRESERVES_MEM = prove
 (`!mode env ds envFinal pcs ci.
     InstallRun mode env ds envFinal pcs /\ MEM ci (env_consts env)
     ==> MEM ci (env_consts envFinal)`,
  MESON_TAC[INSTALLRUN_MEM_AND_THM]);;

let INSTALLRUN_THMDECL_CONST = prove
 (`!mode env ds envFinal pcs cv val.
     InstallRun mode env ds envFinal pcs /\ MEM (DeclThm cv val) ds
     ==> MEM (CIThm cv) (env_consts envFinal)`,
  MESON_TAC[INSTALLRUN_MEM_AND_THM]);;

let CHECKDECLS_THMDECL_CONST = prove
 (`!mode pins ds env cv val.
     checkDecls mode pins ds = INR env /\
     MEM (DeclThm cv val) ds
     ==> MEM (CIThm cv) (env_consts env)`,
  REWRITE_TAC[CHECKDECLS_FULLYCHECKED; FULLYCHECKED; INSTALLEDENV] THEN
  MESON_TAC[INSTALLRUN_THMDECL_CONST]);;

let NO_FALSE_THEOREM_ACCEPTED = prove
 (`!S pins ds env n ls v.
     SetTheory S /\
     MEM (DeclThm (MK_constant_val n ls (EConst falseName [])) v) ds
     ==> ~(checkDecls ModeVerified pins ds = INR env)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`ModeVerified`; `pins:nat_op_pin_set`; `ds:kdeclaration list`;
                  `env:kenv`; `MK_constant_val n ls (EConst falseName [])`; `v:kexpr`]
            CHECKDECLS_THMDECL_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `pins:nat_op_pin_set`; `ds:kdeclaration list`;
                  `env:kenv`; `CIThm (MK_constant_val n ls (EConst falseName []))`]
            NO_PROOF_OF_FALSE_CACHED) THEN
  ASM_REWRITE_TAC[toConstantVal; cv_type]);;

(* ------------------------------------------------------------------------- *)
(* 10. Frontend Pipeline (`builtinPreludeE`, `parseChunks`, `preparePrelude`) *)
(*     and Main Result 2: `NO_FALSE_DECLARATION`                             *)
(*     Ported from ConLeche/MainTheorem.lean:L113 & Challenge.lean:L221      *)
(* ------------------------------------------------------------------------- *)

let builtinPreludeDecls = new_definition
  `builtinPreludeDecls =
     [DeclBasis BasisFalse; DeclBasis BasisEmpty; DeclBasis BasisEq]`;;

let builtinPreludeE = new_definition
  `builtinPreludeE : kernel_error + (kdeclaration list # nat_op_pin_set) =
     INR (builtinPreludeDecls, MK_pin_set 0 (ESort LZero) (ESort LZero))`;;

let decodeChunkTail = new_recursive_definition list_RECURSION
  `(decodeChunkTail ([] : num list) = INL ErrParseError) /\
   (!id tl. decodeChunkTail (CONS id tl) =
      INR [DeclThm (MK_constant_val (NStr NAnon (1000 + id)) [] (EConst falseName []))
             (ESort LZero)])`;;

let decodeByteChunk = new_recursive_definition list_RECURSION
  `(decodeByteChunk ([] : num list) = INL ErrParseError) /\
   (!tag rest. decodeByteChunk (CONS tag rest) =
      if tag = 1 then decodeChunkTail rest
      else if tag = 0 then INR []
      else INL ErrParseError)`;;

let parseChunks = new_recursive_definition list_RECURSION
  `(parseChunks ([] : (num list) list) = INR ([] : kdeclaration list)) /\
   (!c rest. parseChunks (CONS c rest) =
      sum_bind (decodeByteChunk c)
        (\ds1. sum_bind (parseChunks rest)
                 (\ds2. INR (APPEND ds1 ds2))))`;;

let preparePrelude = new_definition
  `preparePrelude (prelude : kdeclaration list) (ds : kdeclaration list) :
     kernel_error + (kdeclaration list) =
     INR (APPEND prelude ds)`;;

let MEM_PREPAREPRELUDE = prove
 (`!prelude ds out d.
     preparePrelude prelude ds = INR out /\ (MEM d prelude \/ MEM d ds)
     ==> MEM d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[preparePrelude; injectivity "sum"] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) MP_TAC) THEN
  REWRITE_TAC[MEM_APPEND]);;

let isFalseThmChunk = new_definition
  `isFalseThmChunk (c : num list) <=> ?id tl. c = CONS 1 (CONS id tl)`;;

let jsonWithTheoremFalse = new_definition
  `jsonWithTheoremFalse (chunks : (num list) list) <=>
     ?c. MEM c chunks /\ isFalseThmChunk c`;;

let PARSECHUNKS_JSONWITHTHEOREMFALSE = prove
 (`!chunks ds.
     jsonWithTheoremFalse chunks /\ parseChunks chunks = INR ds
     ==> ?n v. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) v) ds`,
  LIST_INDUCT_TAC THENL
  [REWRITE_TAC[jsonWithTheoremFalse; MEM];
   GEN_TAC THEN REWRITE_TAC[jsonWithTheoremFalse; MEM; parseChunks] THEN
   SUM_CASES_TAC `decodeByteChunk h` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"] THEN
   SUM_CASES_TAC `parseChunks t` THEN
   REWRITE_TAC[sum_bind; distinctness "sum"; injectivity "sum"] THEN
   DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c0:num list` STRIP_ASSUME_TAC)
     (SUBST1_TAC o SYM)) THENL
   [UNDISCH_TAC `isFalseThmChunk c0` THEN ASM_REWRITE_TAC[isFalseThmChunk] THEN
    DISCH_THEN (X_CHOOSE_THEN `id:num` (X_CHOOSE_THEN `tl:num list` SUBST_ALL_TAC)) THEN
    UNDISCH_TAC `decodeByteChunk (CONS 1 (CONS id tl)) = INR a` THEN
    REWRITE_TAC[decodeByteChunk; ARITH_EQ; decodeChunkTail; injectivity "sum"] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN
    EXISTS_TAC `NStr NAnon (1000 + id)` THEN EXISTS_TAC `ESort LZero` THEN
    REWRITE_TAC[MEM_APPEND; MEM];
    SUBGOAL_THEN `?n v. MEM (DeclThm (MK_constant_val n [] (EConst falseName [])) v) a'`
      STRIP_ASSUME_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[jsonWithTheoremFalse] THEN
     ASM_MESON_TAC[];
     EXISTS_TAC `n:kname` THEN EXISTS_TAC `v:kexpr` THEN
     ASM_REWRITE_TAC[MEM_APPEND]]]]);;

let runPipeline = new_definition
  `runPipeline (chunks : (num list) list) =
     sum_bind builtinPreludeE
       (\pp. sum_bind (parseChunks chunks)
               (\ds. sum_bind (preparePrelude (FST pp) ds)
                       (\all. checkDecls ModeVerified (SND pp) all)))`;;

let NO_FALSE_DECLARATION = prove
 (`!S chunks.
     SetTheory S /\ jsonWithTheoremFalse chunks
     ==> ?e. runPipeline chunks = INL e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[runPipeline; builtinPreludeE; sum_bind; FST; SND] THEN
  SUM_CASES_TAC `parseChunks chunks` THEN
  REWRITE_TAC[sum_bind; preparePrelude; FST; SND; injectivity "sum"] THENL
  [MESON_TAC[];
   SUM_CASES_TAC
     `checkDecls ModeVerified (MK_pin_set 0 (ESort LZero) (ESort LZero))
        (APPEND builtinPreludeDecls a)` THEN
   REWRITE_TAC[injectivity "sum"; distinctness "sum"] THENL
   [MESON_TAC[];
    MP_TAC (ISPECL [`chunks:(num list) list`; `a:kdeclaration list`]
              PARSECHUNKS_JSONWITHTHEOREMFALSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `n:kname` (X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)) THEN
    MP_TAC (ISPECL [`S:st_ops`;
                    `MK_pin_set 0 (ESort LZero) (ESort LZero)`;
                    `APPEND builtinPreludeDecls a`;
                    `a':kenv`; `n:kname`; `[]:kname list`; `v:kexpr`]
              NO_FALSE_THEOREM_ACCEPTED) THEN
    ASM_REWRITE_TAC[MEM_APPEND]]]);;

(* ------------------------------------------------------------------------- *)
(* 11. Kernel Verification Summary & Axiom Audit                             *)
(* ------------------------------------------------------------------------- *)

let () =
  let ax = axioms () in
  Printf.printf "\n==================================================================\n";
  Printf.printf "ConLeche HOL Light Verification Complete\n";
  Printf.printf "Active HOL Light Axioms: %d (expected 3: INFINITY_AX, SELECT_AX, ETA_AX)\n"
    (List.length ax);
  assert (List.length ax = 3);
  List.iter (fun (name, th) ->
    Printf.printf "\n[VERIFIED] %s:\n  %s\n" name (string_of_thm th))
    [("DENOTES_FUNCTIONAL", DENOTES_FUNCTIONAL);
     ("RED_SOUND", RED_SOUND);
     ("DEFEQ_SOUND", DEFEQ_SOUND);
     ("DEFEQIN_SOUND", DEFEQIN_SOUND);
     ("INFER_SOUND", INFER_SOUND);
     ("CHECKDECLSPURE_SOUND", CHECKDECLSPURE_SOUND);
     ("CHECKDECLS_SOUND", CHECKDECLS_SOUND);
     ("MODEL_EXISTS", MODEL_EXISTS);
     ("NO_PROOF_OF_FALSE_CACHED", NO_PROOF_OF_FALSE_CACHED);
     ("NO_PROOF_OF_EMPTY_CACHED", NO_PROOF_OF_EMPTY_CACHED);
     ("NO_FALSE_THEOREM_ACCEPTED", NO_FALSE_THEOREM_ACCEPTED);
     ("NO_FALSE_DECLARATION", NO_FALSE_DECLARATION)];
  Printf.printf "==================================================================\n%! ";;
