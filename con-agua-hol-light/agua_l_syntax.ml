(* ========================================================================= *)
(* agua_l_syntax.ml: Faithful HOL Light port of `AguaL.v` /                  *)
(* `ConAgua/L/{Syntax,Semantics}.lean` over genuine fixed-width `word64`     *)
(* and `byte8` values (from `x64_words.ml`).                                 *)
(*                                                                           *)
(* Implements the complete staged L expression, condition, statement,        *)
(* tiered-array memory, block primitive (`le64`, `copy64`, `copy8w`,         *)
(* `scan8`), and fuel-bounded `exec`/`run` operational semantics, plus       *)
(* core interpreter laws (short-circuiting, bounds, fuel monotonicity),      *)
(* verified inside the 3-axiom HOL Light kernel.                             *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_compiler_bin;;

let l_tiered_INDUCT, l_tiered_RECURSION = define_type
  "l_tiered = MK_tiered num bool";;

let tier_arr = new_recursive_definition l_tiered_RECURSION `tier_arr (MK_tiered a hi) = a`;;
let tier_hi  = new_recursive_definition l_tiered_RECURSION `tier_hi  (MK_tiered a hi) = hi`;;

let l_tier0 = new_definition `l_tier0 a = MK_tiered a F`;;
let l_tierA = new_definition `l_tierA a t = MK_tiered a (ODD (U64 t))`;;

let l_cmp_INDUCT, l_cmp_RECURSION = define_type
  "l_cmp = LC_Eq | LC_Ne | LC_Ult | LC_Ule | LC_Slt | LC_Sle";;

let eval_l_cmp = new_recursive_definition l_cmp_RECURSION
 `(eval_l_cmp LC_Eq  a b <=> a = b) /\
  (eval_l_cmp LC_Ne  a b <=> ~(a = b)) /\
  (eval_l_cmp LC_Ult a b <=> w64_ult a b) /\
  (eval_l_cmp LC_Ule a b <=> w64_ule a b) /\
  (eval_l_cmp LC_Slt a b <=> w64_slt a b) /\
  (eval_l_cmp LC_Sle a b <=> w64_sle a b)`;;

let l_bsrc_INDUCT, l_bsrc_RECURSION = define_type
  "l_bsrc = LArrBytes num | LRomBytes (byte8 list)";;

let l_expr_INDUCT, l_expr_RECURSION = define_type
  "l_expr = LE_Const word64
          | LE_Var num
          | LE_Binary l_binop l_expr l_expr
          | LE_Ld8 num l_expr
          | LE_Ld64 num l_expr
          | LE_Len8 num
          | LE_Len64 num
          | LE_CmpW l_cmp l_expr l_expr
          | LE_Ldc (byte8 list) l_expr
          | LE_Glob num
          | LE_Ld64T num l_expr l_expr
          | LE_Len64T num l_expr
          | LE_Ld8x8 l_bsrc l_expr
          | LE_Ld32T num l_expr l_expr
          | LE_Ld32H num l_expr l_expr bool";;

let l_warr_INDUCT, l_warr_RECURSION = define_type
  "l_warr = LW_Plain num | LW_Tier num l_expr";;

let l_cond_INDUCT, l_cond_RECURSION = define_type
  "l_cond = LC_Compare l_cmp l_expr l_expr
          | LC_And l_cond l_cond
          | LC_Or l_cond l_cond
          | LC_Not l_cond";;

let l_stmt_INDUCT, l_stmt_RECURSION = define_type
  "l_stmt = LS_Skip
          | LS_Assign num l_expr
          | LS_St8 num l_expr l_expr
          | LS_St64 num l_expr l_expr
          | LS_Seq l_stmt l_stmt
          | LS_Ite l_cond l_stmt l_stmt
          | LS_While l_cond l_stmt
          | LS_Break
          | LS_Return (l_expr list)
          | LS_Call (num list) (num list) (l_expr list)
          | LS_Stop l_expr
          | LS_GSet num l_expr
          | LS_St64T num l_expr l_expr l_expr
          | LS_Copy64 l_warr l_expr l_warr l_expr l_expr
          | LS_Copy8W l_warr l_expr l_bsrc l_expr l_expr
          | LS_Scan8 num l_bsrc l_expr l_expr (byte8 list)
          | LS_St32T num l_expr l_expr l_expr";;

let l_fundecl_INDUCT, l_fundecl_RECURSION = define_type
  "l_fundecl = MK_l_fundecl num num l_stmt";;

let fd_nparams = new_recursive_definition l_fundecl_RECURSION `fd_nparams (MK_l_fundecl np nl bd) = np`;;
let fd_nlocals = new_recursive_definition l_fundecl_RECURSION `fd_nlocals (MK_l_fundecl np nl bd) = nl`;;
let fd_body    = new_recursive_definition l_fundecl_RECURSION `fd_body    (MK_l_fundecl np nl bd) = bd`;;

let l_mem_INDUCT, l_mem_RECURSION = define_type
  "l_mem = MK_l_mem (num->byte8 list) (l_tiered->word64 list) (num->word64)";;

let l_bytes   = new_recursive_definition l_mem_RECURSION `l_bytes   (MK_l_mem bs ws gs) = bs`;;
let l_words   = new_recursive_definition l_mem_RECURSION `l_words   (MK_l_mem bs ws gs) = ws`;;
let l_globals = new_recursive_definition l_mem_RECURSION `l_globals (MK_l_mem bs ws gs) = gs`;;

let l_state_INDUCT, l_state_RECURSION = define_type
  "l_state = MK_l_state l_mem (num->word64)";;

let l_heap   = new_recursive_definition l_state_RECURSION `l_heap   (MK_l_state hp lc) = hp`;;
let l_locals = new_recursive_definition l_state_RECURSION `l_locals (MK_l_state hp lc) = lc`;;

let l_error_INDUCT, l_error_RECURSION = define_type
  "l_error = LErr_OutOfFuel | LErr_OutOfBounds | LErr_NoFunction (num list) | LErr_Aborted word64";;

let l_result_INDUCT, l_result_RECURSION = define_type
  "l_result = LOk A | LError l_error";;

let l_signal_INDUCT, l_signal_RECURSION = define_type
  "l_signal = LSig_Normal | LSig_Broke | LSig_Returned (word64 list)";;

let l_bind = new_recursive_definition l_result_RECURSION
 `(!x f. l_bind (LOk x) f = f x) /\
  (!e f. l_bind (LError e) f = LError e)`;;

let l_map_result = new_definition
 `l_map_result f r = l_bind r (\x. LOk (f x))`;;

let l_checked = new_recursive_definition option_RECURSION
 `(l_checked NONE = LError LErr_OutOfBounds) /\
  (!a. l_checked (SOME a) = LOk a)`;;

(* Safe indexed list get/set/drop/take *)
let l_get_n = new_recursive_definition list_RECURSION
 `(!i. l_get_n [] i = NONE) /\
  (!x xs i. l_get_n (CONS x xs) i = if i = 0 then SOME x else l_get_n xs (i - 1))`;;

let l_set_n = new_recursive_definition list_RECURSION
 `(!i v. l_set_n [] i v = []) /\
  (!x xs i v. l_set_n (CONS x xs) i v = if i = 0 then CONS v xs else CONS x (l_set_n xs (i - 1) v))`;;

let l_get_d = new_definition
 `l_get_d d xs i = match l_get_n xs i with NONE -> d | SOME a -> a`;;

let l_drop_n = new_recursive_definition num_RECURSION
 `(!xs. l_drop_n 0 xs = xs) /\
  (!n xs. l_drop_n (SUC n) xs = match xs with [] -> [] | CONS _ t -> l_drop_n n t)`;;

let l_take_n = new_recursive_definition num_RECURSION
 `(!xs. l_take_n 0 xs = []) /\
  (!n xs. l_take_n (SUC n) xs = match xs with [] -> [] | CONS h t -> CONS h (l_take_n n t))`;;

let l_le_bytes = new_recursive_definition list_RECURSION
 `(l_le_bytes [] = 0) /\
  (!b bs. l_le_bytes (CONS b bs) = U8 b + 256 * l_le_bytes bs)`;;

let l_le64 = new_definition
 `l_le64 bs i = W64 (l_le_bytes (l_take_n 8 (l_drop_n i bs)))`;;

let l_src8 = new_recursive_definition l_bsrc_RECURSION
 `(!m a. l_src8 m (LArrBytes a) = l_bytes m a) /\
  (!m d. l_src8 m (LRomBytes d) = d)`;;

let l_len8  = new_definition `l_len8  m a = W64 (LENGTH (l_bytes m a))`;;
let l_len64 = new_definition `l_len64 m a = W64 (LENGTH (l_words m a))`;;

let l_set8 = new_definition
 `l_set8 m a i v =
    MK_l_mem (\b. if b = a then l_set_n (l_bytes m a) (U64 i) (B8 (U64 v)) else l_bytes m b)
             (l_words m) (l_globals m)`;;

let l_set64 = new_definition
 `l_set64 m a i v =
    MK_l_mem (l_bytes m)
             (\b. if b = a then l_set_n (l_words m a) (U64 i) v else l_words m b)
             (l_globals m)`;;

let l_set_global = new_definition
 `l_set_global m g v =
    MK_l_mem (l_bytes m) (l_words m) (\h. if h = g then v else l_globals m h)`;;

let l_half32 = new_definition
 `l_half32 w i =
    if U64 i MOD 2 = 0 then W64 (U64 w MOD 4294967296) else W64 (U64 w DIV 4294967296)`;;

let l_set_half32 = new_definition
 `l_set_half32 w i v =
    if U64 i MOD 2 = 0 then
      W64 ((U64 w DIV 4294967296) * 4294967296 + U64 v MOD 4294967296)
    else
      W64 ((U64 v MOD 4294967296) * 4294967296 + U64 w MOD 4294967296)`;;

let l_set32 = new_definition
 `l_set32 m a i v =
    let j = W64 (U64 i DIV 2) in
    l_set64 m a j (l_set_half32 (l_get_d (W64 0) (l_words m a) (U64 j)) i v)`;;

let l_half32b = new_definition
 `l_half32b high w =
    if high then W64 (U64 w DIV 4294967296) else W64 (U64 w MOD 4294967296)`;;

let l_ld8 = new_definition
 `l_ld8 m a i = l_map_result (\b. W64 (U8 b)) (l_checked (l_get_n (l_bytes m a) (U64 i)))`;;

let l_ld64 = new_definition
 `l_ld64 m a i = l_checked (l_get_n (l_words m a) (U64 i))`;;

let l_ldc = new_definition
 `l_ldc d i = l_map_result (\b. W64 (U8 b)) (l_checked (l_get_n d (U64 i)))`;;

let l_ld8x8 = new_definition
 `l_ld8x8 m s i =
    let b = l_src8 m s in
    if U64 i + 8 <= LENGTH b then LOk (l_le64 b (U64 i)) else LError LErr_OutOfBounds`;;

let l_ld32 = new_definition
 `l_ld32 m a i = l_bind (l_checked (l_get_n (l_words m a) (U64 i DIV 2))) (\w. LOk (l_half32 w i))`;;

(* Expression, array target, condition, and argument evaluation *)
let l_eval_e = new_recursive_definition l_expr_RECURSION
 `(!w s. l_eval_e (LE_Const w) s = LOk w) /\
  (!x s. l_eval_e (LE_Var x) s = LOk (l_locals s x)) /\
  (!op a b s. l_eval_e (LE_Binary op a b) s =
     l_bind (l_eval_e a s) (\x. l_bind (l_eval_e b s) (\y. LOk (eval_l_bin op x y)))) /\
  (!a i s. l_eval_e (LE_Ld8 a i) s =
     l_bind (l_eval_e i s) (\j. l_ld8 (l_heap s) a j)) /\
  (!a i s. l_eval_e (LE_Ld64 a i) s =
     l_bind (l_eval_e i s) (\j. l_ld64 (l_heap s) (l_tier0 a) j)) /\
  (!a s. l_eval_e (LE_Len8 a) s = LOk (l_len8 (l_heap s) a)) /\
  (!a s. l_eval_e (LE_Len64 a) s = LOk (l_len64 (l_heap s) (l_tier0 a))) /\
  (!c a b s. l_eval_e (LE_CmpW c a b) s =
     l_bind (l_eval_e a s) (\x. l_bind (l_eval_e b s) (\y. LOk (if eval_l_cmp c x y then W64 1 else W64 0)))) /\
  (!d i s. l_eval_e (LE_Ldc d i) s =
     l_bind (l_eval_e i s) (\j. l_ldc d j)) /\
  (!g s. l_eval_e (LE_Glob g) s = LOk (l_globals (l_heap s) g)) /\
  (!a t i s. l_eval_e (LE_Ld64T a t i) s =
     l_bind (l_eval_e t s) (\u. l_bind (l_eval_e i s) (\j. l_ld64 (l_heap s) (l_tierA a u) j))) /\
  (!a t s. l_eval_e (LE_Len64T a t) s =
     l_bind (l_eval_e t s) (\u. LOk (l_len64 (l_heap s) (l_tierA a u)))) /\
  (!b i s. l_eval_e (LE_Ld8x8 b i) s =
     l_bind (l_eval_e i s) (\j. l_ld8x8 (l_heap s) b j)) /\
  (!a t i s. l_eval_e (LE_Ld32T a t i) s =
     l_bind (l_eval_e t s) (\u. l_bind (l_eval_e i s) (\j. l_ld32 (l_heap s) (l_tierA a u) j))) /\
  (!a t i high s. l_eval_e (LE_Ld32H a t i high) s =
     l_bind (l_eval_e t s) (\u. l_bind (l_eval_e i s) (\j.
       l_bind (l_ld64 (l_heap s) (l_tierA a u) j) (\w. LOk (l_half32b high w)))))`;;

let l_eval_warr = new_recursive_definition l_warr_RECURSION
 `(!a s. l_eval_warr (LW_Plain a) s = LOk (l_tier0 a)) /\
  (!a t s. l_eval_warr (LW_Tier a t) s = l_bind (l_eval_e t s) (\u. LOk (l_tierA a u)))`;;

let l_eval_c = new_recursive_definition l_cond_RECURSION
 `(!c a b s. l_eval_c (LC_Compare c a b) s =
     l_bind (l_eval_e a s) (\x. l_bind (l_eval_e b s) (\y. LOk (eval_l_cmp c x y)))) /\
  (!p q s. l_eval_c (LC_And p q) s =
     l_bind (l_eval_c p s) (\b. if b then l_eval_c q s else LOk F)) /\
  (!p q s. l_eval_c (LC_Or p q) s =
     l_bind (l_eval_c p s) (\b. if b then LOk T else l_eval_c q s)) /\
  (!p s. l_eval_c (LC_Not p) s =
     l_bind (l_eval_c p s) (\b. LOk (~b)))`;;

let l_eval_args = new_recursive_definition list_RECURSION
 `(!s. l_eval_args [] s = LOk []) /\
  (!e es s. l_eval_args (CONS e es) s =
     l_bind (l_eval_e e s) (\v. l_bind (l_eval_args es s) (\vs. LOk (CONS v vs))))`;;

let l_set_loc  = new_definition `l_set_loc  s x v = MK_l_state (l_heap s) (\y. if y = x then v else l_locals s y)`;;
let l_set_heap = new_definition `l_set_heap s m   = MK_l_state m (l_locals s)`;;

let l_set_locs = new_recursive_definition list_RECURSION
 `(!s vs. l_set_locs [] s vs = s) /\
  (!x xs s vs. l_set_locs (CONS x xs) s vs =
     l_set_locs xs (l_set_loc s x (match vs with [] -> W64 0 | CONS h _ -> h))
                   (match vs with [] -> [] | CONS _ t -> t))`;;

let l_lookup = new_recursive_definition list_RECURSION
 `(!f. l_lookup [] f = NONE) /\
  (!p ps f. l_lookup (CONS p ps) f = if FST p = f then SOME (SND p) else l_lookup ps f)`;;

let l_ret_val = new_recursive_definition l_signal_RECURSION
 `(l_ret_val LSig_Normal = []) /\
  (l_ret_val LSig_Broke = []) /\
  (!vs. l_ret_val (LSig_Returned vs) = vs)`;;

let l_locals_init = new_definition
 `l_locals_init vs x = l_get_d (W64 0) vs x`;;

let l_invoke = new_definition
 `l_invoke p k f vs s =
    match l_lookup p f with
    | NONE -> LError (LErr_NoFunction f)
    | SOME fd ->
        l_bind (k (fd_body fd) (MK_l_state (l_heap s) (l_locals_init vs)))
               (\r. LOk (l_ret_val (FST r), MK_l_state (l_heap (SND r)) (l_locals s)))`;;

let l_copy64 = new_recursive_definition num_RECURSION
 `(!m d di s si. l_copy64 0 m d di s si = m) /\
  (!n m d di s si. l_copy64 (SUC n) m d di s si =
     l_copy64 n (l_set64 m d di (l_get_d (W64 0) (l_words m s) (U64 si)))
                d (w64_add di (W64 1)) s (w64_add si (W64 1)))`;;

let l_copy8w = new_recursive_definition num_RECURSION
 `(!m d di bs si. l_copy8w 0 m d di bs si = m) /\
  (!n m d di bs si. l_copy8w (SUC n) m d di bs si =
     l_copy8w n (l_set64 m d di (W64 (U8 (l_get_d (B8 0) bs (U64 si)))))
                d (w64_add di (W64 1)) bs (w64_add si (W64 1)))`;;

let l_scan_tail = new_recursive_definition list_RECURSION
 `(!classes i e. l_scan_tail [] classes i e = i) /\
  (!b bs classes i e. l_scan_tail (CONS b bs) classes i e =
     if i < e then
       if U8 (l_get_d (B8 0) classes (U8 b)) = 0 then l_scan_tail bs classes (SUC i) e else i
     else i)`;;

let l_scan_n = new_definition
 `l_scan_n bs classes i e = l_scan_tail (l_drop_n i bs) classes i e`;;

let l_step = new_recursive_definition l_stmt_RECURSION
 `(!p k s. l_step p k LS_Skip s = LOk (LSig_Normal, s)) /\
  (!p k x e s. l_step p k (LS_Assign x e) s =
     l_bind (l_eval_e e s) (\v. LOk (LSig_Normal, l_set_loc s x v))) /\
  (!p k a i e s. l_step p k (LS_St8 a i e) s =
     l_bind (l_eval_e i s) (\j. l_bind (l_eval_e e s) (\v.
       if U64 j < LENGTH (l_bytes (l_heap s) a) then
         LOk (LSig_Normal, l_set_heap s (l_set8 (l_heap s) a j v))
       else LError LErr_OutOfBounds))) /\
  (!p k a i e s. l_step p k (LS_St64 a i e) s =
     l_bind (l_eval_e i s) (\j. l_bind (l_eval_e e s) (\v.
       if U64 j < LENGTH (l_words (l_heap s) (l_tier0 a)) then
         LOk (LSig_Normal, l_set_heap s (l_set64 (l_heap s) (l_tier0 a) j v))
       else LError LErr_OutOfBounds))) /\
  (!p k a b s. l_step p k (LS_Seq a b) s =
     l_bind (l_step p k a s) (\r.
       match FST r with
       | LSig_Normal -> l_step p k b (SND r)
       | _ -> LOk r)) /\
  (!p k c a b s. l_step p k (LS_Ite c a b) s =
     l_bind (l_eval_c c s) (\v. if v then l_step p k a s else l_step p k b s)) /\
  (!p k c a s. l_step p k (LS_While c a) s =
     l_bind (l_eval_c c s) (\v.
       if v then
         l_bind (l_step p k a s) (\r.
           match FST r with
           | LSig_Normal -> k (LS_While c a) (SND r)
           | LSig_Broke -> LOk (LSig_Normal, SND r)
           | LSig_Returned vs -> LOk (LSig_Returned vs, SND r))
       else LOk (LSig_Normal, s))) /\
  (!p k s. l_step p k LS_Break s = LOk (LSig_Broke, s)) /\
  (!p k es s. l_step p k (LS_Return es) s =
     l_bind (l_eval_args es s) (\vs. LOk (LSig_Returned vs, s))) /\
  (!p k xs f args s. l_step p k (LS_Call xs f args) s =
     l_bind (l_eval_args args s) (\vs.
       l_bind (l_invoke p k f vs s) (\r. LOk (LSig_Normal, l_set_locs xs (SND r) (FST r))))) /\
  (!p k e s. l_step p k (LS_Stop e) s =
     l_bind (l_eval_e e s) (\v. LError (LErr_Aborted v))) /\
  (!p k g e s. l_step p k (LS_GSet g e) s =
     l_bind (l_eval_e e s) (\v. LOk (LSig_Normal, l_set_heap s (l_set_global (l_heap s) g v)))) /\
  (!p k a t i e s. l_step p k (LS_St64T a t i e) s =
     l_bind (l_eval_e t s) (\u. l_bind (l_eval_e i s) (\j. l_bind (l_eval_e e s) (\v.
       if U64 j < LENGTH (l_words (l_heap s) (l_tierA a u)) then
         LOk (LSig_Normal, l_set_heap s (l_set64 (l_heap s) (l_tierA a u) j v))
       else LError LErr_OutOfBounds)))) /\
  (!p k d di a si n s. l_step p k (LS_Copy64 d di a si n) s =
     l_bind (l_eval_warr d s) (\da. l_bind (l_eval_e di s) (\i.
       l_bind (l_eval_warr a s) (\sa. l_bind (l_eval_e si s) (\j. l_bind (l_eval_e n s) (\v.
         if U64 i + U64 v <= LENGTH (l_words (l_heap s) da) /\
            U64 j + U64 v <= LENGTH (l_words (l_heap s) sa) then
           LOk (LSig_Normal, l_set_heap s (l_copy64 (U64 v) (l_heap s) da i sa j))
         else LError LErr_OutOfBounds)))))) /\
  (!p k d di a si n s. l_step p k (LS_Copy8W d di a si n) s =
     l_bind (l_eval_warr d s) (\da. l_bind (l_eval_e di s) (\i.
       l_bind (l_eval_e si s) (\j. l_bind (l_eval_e n s) (\v.
         if U64 i + U64 v <= LENGTH (l_words (l_heap s) da) /\
            U64 j + U64 v <= LENGTH (l_src8 (l_heap s) a) then
           LOk (LSig_Normal, l_set_heap s (l_copy8w (U64 v) (l_heap s) da i (l_src8 (l_heap s) a) j))
         else LError LErr_OutOfBounds))))) /\
  (!p k x a i e classes s. l_step p k (LS_Scan8 x a i e classes) s =
     l_bind (l_eval_e i s) (\vi. l_bind (l_eval_e e s) (\ve.
       if U64 vi <= U64 ve /\ U64 ve <= LENGTH (l_src8 (l_heap s) a) then
         LOk (LSig_Normal, l_set_loc s x (W64 (l_scan_n (l_src8 (l_heap s) a) classes (U64 vi) (U64 ve))))
       else LError LErr_OutOfBounds))) /\
  (!p k a t i e s. l_step p k (LS_St32T a t i e) s =
     l_bind (l_eval_e t s) (\u. l_bind (l_eval_e i s) (\j. l_bind (l_eval_e e s) (\v.
       if U64 j DIV 2 < LENGTH (l_words (l_heap s) (l_tierA a u)) then
         LOk (LSig_Normal, l_set_heap s (l_set32 (l_heap s) (l_tierA a u) j v))
       else LError LErr_OutOfBounds))))`;;

let l_exec = new_recursive_definition num_RECURSION
 `(!p c s. l_exec p 0 c s = LError LErr_OutOfFuel) /\
  (!p n c s. l_exec p (SUC n) c s = l_step p (l_exec p n) c s)`;;

let l_run = new_definition
 `l_run p fuel f vs m =
    l_bind (l_invoke p (l_exec p fuel) f vs (MK_l_state m (l_locals_init [])))
           (\r. LOk (FST r, l_heap (SND r)))`;;

(* Core interpreter laws *)
let AGUA_L_GET_N_EL = prove
 (`!(xs:A list) i. i < LENGTH xs ==> l_get_n xs i = SOME (EL i xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[LENGTH; l_get_n; EL; HD; TL; NOT_SUC; SUC_SUB1; LT_SUC] THEN
  ASM_SIMP_TAC[]);;

let AGUA_L_GET_N_NONE = prove
 (`!(xs:A list) i. LENGTH xs <= i ==> l_get_n xs i = NONE`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; l_get_n] THEN
  GEN_TAC THEN STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[LE; NOT_SUC];
    REWRITE_TAC[NOT_SUC; SUC_SUB1; LE_SUC] THEN ASM_SIMP_TAC[]]);;

let AGUA_L_EVALC_AND_FALSE = prove
 (`!p q s. l_eval_c p s = LOk F ==> l_eval_c (LC_And p q) s = LOk F`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[l_eval_c; l_bind]);;

let AGUA_L_EVALC_OR_TRUE = prove
 (`!p q s. l_eval_c p s = LOk T ==> l_eval_c (LC_Or p q) s = LOk T`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[l_eval_c; l_bind]);;

let AGUA_L_EXEC_ZERO = prove
 (`!p c s. l_exec p 0 c s = LError LErr_OutOfFuel`,
  REWRITE_TAC[l_exec]);;

let AGUA_L_EXEC_UNROLL = prove
 (`!p n c s. l_exec p (SUC n) c s = l_step p (l_exec p n) c s`,
  REWRITE_TAC[l_exec]);;

(* Fuel monotonicity: any non-OutOfFuel execution result persists under extra fuel *)
let AGUA_L_STEP_MONO = prove
 (`!p k1 k2 c s.
     (!c' s'. ~(k1 c' s' = LError LErr_OutOfFuel) ==> k2 c' s' = k1 c' s') ==>
     ~(l_step p k1 c s = LError LErr_OutOfFuel) ==>
     l_step p k2 c s = l_step p k1 c s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC (`s:l_state`, `s:l_state`) THEN
  SPEC_TAC (`c:l_stmt`, `c:l_stmt`) THEN
  MATCH_MP_TAC l_stmt_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN TRY (REWRITE_TAC[l_step] THEN NO_TAC) THENL
   [(* LS_Seq *)
    DISCH_THEN (fun h -> let ih1 = CONJUNCT1 h and ih2 = CONJUNCT2 h in
      GEN_TAC THEN REWRITE_TAC[l_step] THEN
      DISJ_CASES_THEN2 (X_CHOOSE_THEN `a:l_signal#l_state` ASSUME_TAC)
                       (X_CHOOSE_THEN `e:l_error` ASSUME_TAC)
        (ISPEC `l_step p k1 a0 s` (cases "l_result")) THENL
       [SUBGOAL_THEN `l_step p k2 a0 s = l_step p k1 a0 s` SUBST1_TAC THENL
         [MATCH_MP_TAC ih1 THEN ASM_REWRITE_TAC[distinctness "l_result"]; ALL_TAC] THEN
        ASM_REWRITE_TAC[l_bind] THEN
        STRUCT_CASES_TAC (SPEC `FST (a:l_signal#l_state)` (cases "l_signal")) THEN
        REWRITE_TAC[] THEN
        DISCH_TAC THEN MATCH_MP_TAC ih2 THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[l_bind; injectivity "l_result"] THEN DISCH_TAC THEN
        SUBGOAL_THEN `l_step p k2 a0 s = l_step p k1 a0 s` SUBST1_TAC THENL
         [MATCH_MP_TAC ih1 THEN ASM_REWRITE_TAC[injectivity "l_result"];
          ASM_REWRITE_TAC[l_bind]]]);
    (* LS_Ite *)
    DISCH_THEN (fun h -> let ih1 = CONJUNCT1 h and ih2 = CONJUNCT2 h in
      GEN_TAC THEN REWRITE_TAC[l_step] THEN
      STRUCT_CASES_TAC (ISPEC `l_eval_c a0 s` (cases "l_result")) THEN
      REWRITE_TAC[l_bind] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THENL
       [MATCH_MP_TAC ih1 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ih2 THEN ASM_REWRITE_TAC[]]);
    (* LS_While *)
    DISCH_THEN (fun ih ->
      GEN_TAC THEN REWRITE_TAC[l_step] THEN
      STRUCT_CASES_TAC (ISPEC `l_eval_c a0 s` (cases "l_result")) THEN
      REWRITE_TAC[l_bind] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISJ_CASES_THEN2 (X_CHOOSE_THEN `a':l_signal#l_state` ASSUME_TAC)
                       (X_CHOOSE_THEN `e':l_error` ASSUME_TAC)
        (ISPEC `l_step p k1 a1 s` (cases "l_result")) THENL
       [SUBGOAL_THEN `l_step p k2 a1 s = l_step p k1 a1 s` SUBST1_TAC THENL
         [MATCH_MP_TAC ih THEN ASM_REWRITE_TAC[distinctness "l_result"]; ALL_TAC] THEN
        ASM_REWRITE_TAC[l_bind] THEN
        STRUCT_CASES_TAC (SPEC `FST (a':l_signal#l_state)` (cases "l_signal")) THEN
        REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[l_bind; injectivity "l_result"] THEN DISCH_TAC THEN
        SUBGOAL_THEN `l_step p k2 a1 s = l_step p k1 a1 s` SUBST1_TAC THENL
         [MATCH_MP_TAC ih THEN ASM_REWRITE_TAC[injectivity "l_result"];
          ASM_REWRITE_TAC[l_bind]]]);
    (* LS_Call *)
    REWRITE_TAC[l_step] THEN
    DISJ_CASES_THEN2 (X_CHOOSE_THEN `vs:word64 list` SUBST1_TAC)
                     (X_CHOOSE_THEN `ea:l_error` SUBST1_TAC)
      (ISPEC `l_eval_args a2 s` (cases "l_result")) THENL
     [REWRITE_TAC[l_bind; l_invoke] THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `fd:l_fundecl` SUBST1_TAC)
        (ISPEC `l_lookup (p:(num list#l_fundecl)list) a1` (cases "option")) THENL
       [REWRITE_TAC[l_bind];
        REWRITE_TAC[l_bind] THEN
        DISJ_CASES_THEN2 (X_CHOOSE_THEN `res:l_signal#l_state` ASSUME_TAC)
                         (X_CHOOSE_THEN `ek:l_error` ASSUME_TAC)
          (ISPEC `(k1:l_stmt->l_state->(l_signal#l_state)l_result) (fd_body fd) (MK_l_state (l_heap s) (l_locals_init vs))` (cases "l_result")) THENL
         [DISCH_TAC THEN
          SUBGOAL_THEN `(k2:l_stmt->l_state->(l_signal#l_state)l_result) (fd_body fd) (MK_l_state (l_heap s) (l_locals_init vs)) =
                        (k1:l_stmt->l_state->(l_signal#l_state)l_result) (fd_body fd) (MK_l_state (l_heap s) (l_locals_init vs))` SUBST1_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[distinctness "l_result"];
            REWRITE_TAC[]];
          ASM_REWRITE_TAC[l_bind; injectivity "l_result"] THEN DISCH_TAC THEN
          SUBGOAL_THEN `(k2:l_stmt->l_state->(l_signal#l_state)l_result) (fd_body fd) (MK_l_state (l_heap s) (l_locals_init vs)) =
                        (k1:l_stmt->l_state->(l_signal#l_state)l_result) (fd_body fd) (MK_l_state (l_heap s) (l_locals_init vs))` SUBST1_TAC THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[injectivity "l_result"];
            ASM_REWRITE_TAC[l_bind]]]];
      REWRITE_TAC[l_bind]]]);;

let AGUA_L_EXEC_MONO = prove
 (`!f1 f2 p c s.
     f1 <= f2 /\ ~(l_exec p f1 c s = LError LErr_OutOfFuel) ==>
     l_exec p f2 c s = l_exec p f1 c s`,
  INDUCT_TAC THEN REWRITE_TAC[l_exec] THEN
  GEN_TAC THEN STRUCT_CASES_TAC (SPEC `f2:num` num_CASES) THEN
  REWRITE_TAC[LE; NOT_SUC; LE_SUC; l_exec] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] AGUA_L_STEP_MONO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let agua_l_theorems = [
  "AGUA_L_GET_N_EL", AGUA_L_GET_N_EL;
  "AGUA_L_GET_N_NONE", AGUA_L_GET_N_NONE;
  "AGUA_L_EVALC_AND_FALSE", AGUA_L_EVALC_AND_FALSE;
  "AGUA_L_EVALC_OR_TRUE", AGUA_L_EVALC_OR_TRUE;
  "AGUA_L_EXEC_ZERO", AGUA_L_EXEC_ZERO;
  "AGUA_L_EXEC_UNROLL", AGUA_L_EXEC_UNROLL;
  "AGUA_L_STEP_MONO", AGUA_L_STEP_MONO;
  "AGUA_L_EXEC_MONO", AGUA_L_EXEC_MONO];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed agua_l theorem: " ^ name);
    Printf.printf "[AGUA L VERIFIED] %s\n%!" name)
    agua_l_theorems;;
