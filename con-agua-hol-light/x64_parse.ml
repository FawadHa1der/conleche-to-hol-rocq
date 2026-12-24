(* ========================================================================= *)
(* x64_parse.ml: Faithful HOL Light port of `X64Parse.v` /                   *)
(* `ConAgua/AsmFile/Parse.lean` for the pinned ConAgua x64 assembly dialect. *)
(*                                                                           *)
(* Parses real GNU/AT&T x64 assembly text lines (encoded as ASCII `num list`) *)
(* directly into `x64_dir` (`XDirLabel` / `XDirInstr`), proves chunk         *)
(* composition (`XP_PARSE_LINES_APPEND`), proves concrete parsing of the     *)
(* literal `ca_start` and `ca_drv_decline` lines from unmodified `checker.s` *)
(* (SHA-256 87089d5c...), and composes with `X64_DRIVER_DECLINES_SMALL_REGION`*)
(* inside the 3-axiom HOL Light kernel.                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;

let xp_obind = new_recursive_definition option_RECURSION
 `(!f. xp_obind NONE f = NONE) /\
  (!a f. xp_obind (SOME a) f = f a)`;;

let xp_omap = new_recursive_definition option_RECURSION
 `(!f. xp_omap f NONE = NONE) /\
  (!f a. xp_omap f (SOME a) = SOME (f a))`;;

let xp_strip = new_recursive_definition list_RECURSION
 `(!s. xp_strip [] s = SOME s) /\
  (!a p s. xp_strip (CONS a p) s =
     match s with
     | [] -> NONE
     | CONS b r -> if a = b then xp_strip p r else NONE)`;;

let xp_starts = new_definition
 `xp_starts p s <=> match xp_strip p s with NONE -> F | SOME _ -> T`;;

let xp_break_at = new_recursive_definition list_RECURSION
 `(!c. xp_break_at c [] = ([], NONE)) /\
  (!c d r. xp_break_at c (CONS d r) =
     if c = d then ([], SOME r)
     else let p = xp_break_at c r in (CONS d (FST p), SND p))`;;

let xp_split_comma = new_recursive_definition list_RECURSION
 `(xp_split_comma [] = [[]]) /\
  (!c r. xp_split_comma (CONS c r) =
     if c = 44 then CONS [] (xp_split_comma r)
     else match xp_split_comma r with
          | [] -> [[c]]
          | CONS a rest -> CONS (CONS c a) rest)`;;

let xp_split_args_aux = new_recursive_definition list_RECURSION
 `(!sk. xp_split_args_aux [] sk = [[]]) /\
  (!c r sk. xp_split_args_aux (CONS c r) sk =
     if sk then xp_split_args_aux r F
     else match r with
          | [] -> [[c]]
          | CONS d _ ->
              if c = 44 /\ d = 32 then CONS [] (xp_split_args_aux r T)
              else match xp_split_args_aux r F with
                   | [] -> [[c]]
                   | CONS a rest -> CONS (CONS c a) rest)`;;

let xp_split_args = new_definition
 `xp_split_args s = xp_split_args_aux s F`;;

let xp_strip_last = new_recursive_definition list_RECURSION
 `(!c. xp_strip_last c [] = NONE) /\
  (!c d r. xp_strip_last c (CONS d r) =
     match r with
     | [] -> if c = d then SOME [] else NONE
     | CONS e t -> xp_omap (CONS d) (xp_strip_last c r))`;;

let xp_between = new_definition `xp_between lo hi c <=> lo <= c /\ c <= hi`;;
let xp_alpha = new_definition `xp_alpha c <=> xp_between 65 90 c \/ xp_between 97 122 c`;;
let xp_initial = new_definition `xp_initial c <=> xp_alpha c \/ c = 95 \/ c = 46`;;
let xp_subsequent = new_definition `xp_subsequent c <=> xp_initial c \/ xp_between 48 57 c`;;

let xp_all_chars = new_recursive_definition list_RECURSION
 `(!p. xp_all_chars p [] <=> T) /\
  (!p c r. xp_all_chars p (CONS c r) <=> p c /\ xp_all_chars p r)`;;

let xp_is_name = new_recursive_definition list_RECURSION
 `(xp_is_name [] <=> F) /\
  (!c r. xp_is_name (CONS c r) <=> xp_initial c /\ xp_all_chars xp_subsequent r)`;;

let xp_name = new_definition `xp_name s = if xp_is_name s then SOME s else NONE`;;

let xp_digits = new_recursive_definition list_RECURSION
 `(!acc. xp_digits [] acc = SOME acc) /\
  (!c r acc. xp_digits (CONS c r) acc =
     if xp_between 48 57 c then xp_digits r (10 * acc + (c - 48)) else NONE)`;;

let xp_decimal = new_recursive_definition list_RECURSION
 `(xp_decimal [] = NONE) /\
  (!c r. xp_decimal (CONS c r) =
     if c = 48 /\ ~(r = []) then NONE else xp_digits (CONS c r) 0)`;;

let xp_word_imm = new_definition
 `xp_word_imm s =
    match xp_strip [45] s with
    | SOME t -> xp_obind (xp_decimal t) (\n. if n <= WORD64_HALF then SOME (W64 (WORD64_MOD - n)) else NONE)
    | NONE -> xp_obind (xp_decimal s) (\n. if n < WORD64_HALF then SOME (W64 n) else NONE)`;;

let xp_reg64 = new_definition
 `xp_reg64 s =
    if s = [37;114;97;120] then SOME RAX else
    if s = [37;114;98;120] then SOME RBX else
    if s = [37;114;99;120] then SOME RCX else
    if s = [37;114;100;120] then SOME RDX else
    if s = [37;114;115;105] then SOME RSI else
    if s = [37;114;100;105] then SOME RDI else
    if s = [37;114;115;112] then SOME RSP else
    if s = [37;114;98;112] then SOME RBP else
    if s = [37;114;56] then SOME R8 else
    if s = [37;114;57] then SOME R9 else
    if s = [37;114;49;48] then SOME R10 else
    if s = [37;114;49;49] then SOME R11 else
    if s = [37;114;49;50] then SOME R12 else
    if s = [37;114;49;51] then SOME R13 else
    if s = [37;114;49;52] then SOME R14 else
    if s = [37;114;49;53] then SOME R15 else NONE`;;

let xp_scale = new_definition
 `xp_scale s =
    if s = [49] then SOME Sc1 else
    if s = [50] then SOME Sc2 else
    if s = [52] then SOME Sc4 else
    if s = [56] then SOME Sc8 else NONE`;;

let xp_mem = new_definition
 `xp_mem s =
    let p = xp_break_at 40 s in
    xp_obind (SND p) (\rest.
      xp_obind (xp_strip_last 41 rest) (\inner.
        xp_obind (if FST p = [] then SOME (W64 0) else xp_word_imm (FST p)) (\disp.
          match xp_split_comma inner with
          | [b] -> xp_obind (xp_reg64 b) (\rb. SOME (MK_addr rb NONE disp))
          | [b; x; sc] ->
              xp_obind (xp_reg64 b) (\rb.
                xp_obind (xp_reg64 x) (\rx.
                  xp_obind (xp_scale sc) (\rsc. SOME (MK_addr rb (SOME (rx, rsc)) disp))))
          | _ -> NONE)))`;;

let xp_rm = new_definition
 `xp_rm s = if xp_starts [37] s then xp_omap XReg (xp_reg64 s) else xp_omap XMem (xp_mem s)`;;

let xp_opnd = new_definition
 `xp_opnd s =
    match xp_strip [36] s with
    | SOME t -> xp_omap XImm (xp_word_imm t)
    | NONE -> xp_omap XRM (xp_rm s)`;;

let xp_count = new_definition
 `xp_count s =
    if s = [37;99;108] then SOME XCLow
    else xp_obind (xp_strip [36] s) (\t. xp_omap XCImm (xp_decimal t))`;;

let xp_cc = new_definition
 `xp_cc s =
    if s = [111] then SOME CO else
    if s = [110;111] then SOME CNO else
    if s = [98] then SOME CB else
    if s = [97;101] then SOME CAE else
    if s = [101] then SOME CE else
    if s = [110;101] then SOME CNE else
    if s = [98;101] then SOME CBE else
    if s = [97] then SOME CA else
    if s = [115] then SOME CS else
    if s = [110;115] then SOME CNS else
    if s = [112] then SOME CP else
    if s = [110;112] then SOME CNP else
    if s = [108] then SOME CL else
    if s = [103;101] then SOME CGE else
    if s = [108;101] then SOME CLE else
    if s = [103] then SOME CG else NONE`;;

let xp_two = new_definition
 `xp_two args =
    match args with
    | [a; b] ->
        if ~xp_starts [37] a /\ ~xp_starts [36] a /\ ~xp_starts [37] b then NONE
        else SOME (a, b)
    | _ -> NONE`;;

let xp_one = new_definition
 `xp_one (args:(num list) list) = match args with [a] -> SOME a | _ -> NONE`;;

let xp_binop = new_definition
 `xp_binop op args =
    xp_obind (xp_two args) (\p.
      xp_obind (xp_opnd (FST p)) (\src.
        xp_obind (xp_rm (SND p)) (\dst. SOME (XBin op dst src))))`;;

let xp_shiftop = new_definition
 `xp_shiftop sh args =
    xp_obind (xp_two args) (\p.
      xp_obind (xp_count (FST p)) (\cnt.
        xp_obind (xp_rm (SND p)) (\dst. SOME (XShift sh dst cnt))))`;;

let xp_instr = new_definition
 `xp_instr line =
    let p = xp_break_at 32 line in
    let mn = FST p in
    let args = match SND p with NONE -> [] | SOME t -> xp_split_args t in
    if mn = [109;111;118;113] then
      xp_obind (xp_two args) (\q. xp_obind (xp_opnd (FST q)) (\src. xp_obind (xp_rm (SND q)) (\dst. SOME (XMov64 dst src))))
    else if mn = [97;100;100;113] then xp_binop XAdd args
    else if mn = [115;117;98;113] then xp_binop XSub args
    else if mn = [97;110;100;113] then xp_binop XAnd args
    else if mn = [111;114;113] then xp_binop XOr args
    else if mn = [120;111;114;113] then xp_binop XXor args
    else if mn = [99;109;112;113] then
      xp_obind (xp_two args) (\q. xp_obind (xp_opnd (FST q)) (\src. xp_obind (xp_rm (SND q)) (\dst. SOME (XCmp dst src))))
    else if mn = [105;109;117;108;113] then
      xp_obind (xp_two args) (\q. xp_obind (xp_opnd (FST q)) (\src. xp_obind (xp_reg64 (SND q)) (\dst. SOME (XIMul dst src))))
    else if mn = [109;117;108;113] then
      xp_obind (xp_one args) (\a. xp_omap XMul (xp_rm a))
    else if mn = [115;104;108;113] then xp_shiftop XShl args
    else if mn = [115;104;114;113] then xp_shiftop XShr args
    else if mn = [115;97;114;113] then xp_shiftop XSar args
    else if mn = [108;101;97] then
      xp_obind (xp_two args) (\q. xp_obind (xp_mem (FST q)) (\src. xp_obind (xp_reg64 (SND q)) (\dst. SOME (XLea dst src))))
    else if mn = [112;117;115;104;113] then
      xp_obind (xp_one args) (\a. xp_omap XPush (xp_opnd a))
    else if mn = [112;111;112;113] then
      xp_obind (xp_one args) (\a. xp_omap XPop (xp_rm a))
    else if mn = [106;109;112] then
      xp_obind (xp_one args) (\a. xp_omap XJump (xp_name a))
    else if mn = [99;97;108;108] then
      xp_obind (xp_one args) (\a. xp_omap XCall (xp_name a))
    else if mn = [114;101;116] then
      if args = [] then SOME XRet else NONE
    else
      match xp_strip [99;109;111;118] mn with
      | SOME t -> xp_obind (xp_cc t) (\c. xp_obind (xp_two args) (\q.
                    xp_obind (xp_rm (FST q)) (\src. xp_obind (xp_reg64 (SND q)) (\dst. SOME (XCmov c dst src)))))
      | NONE -> xp_obind (xp_strip [106] mn) (\t.
                  xp_obind (xp_cc t) (\c. xp_obind (xp_one args) (\a.
                    xp_obind (xp_name a) (\l. SOME (XJumpIf c l)))))`;;

let xp_parse_text_line = new_definition
 `xp_parse_text_line line =
    if line = [] then SOME []
    else if line = [46;116;101;120;116] then SOME []
    else match xp_strip [46;103;108;111;98;108;32] line with
         | SOME s -> xp_obind (xp_name s) (\u. SOME [])
         | NONE ->
             match xp_strip_last 58 line with
             | SOME l -> xp_obind (xp_name l) (\lab. SOME [XDirLabel lab])
             | NONE -> xp_obind (xp_instr line) (\ins. SOME [XDirInstr ins])`;;

let xp_parse_text_lines = new_recursive_definition list_RECURSION
 `(xp_parse_text_lines [] = SOME []) /\
  (!l ls. xp_parse_text_lines (CONS l ls) =
     xp_obind (xp_parse_text_line l) (\ds.
       xp_obind (xp_parse_text_lines ls) (\rest. SOME (APPEND ds rest))))`;;

let XP_PARSE_LINES_APPEND = prove
 (`!ls rs.
     xp_parse_text_lines (APPEND ls rs) =
       xp_obind (xp_parse_text_lines ls) (\a.
         xp_obind (xp_parse_text_lines rs) (\b. SOME (APPEND a b)))`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[APPEND; xp_parse_text_lines; xp_obind] THENL
   [STRUCT_CASES_TAC (ISPEC `xp_parse_text_lines rs` (cases "option")) THEN
    REWRITE_TAC[xp_obind; APPEND];
    STRUCT_CASES_TAC (ISPEC `xp_parse_text_line h` (cases "option")) THEN
    REWRITE_TAC[xp_obind] THEN ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC (ISPEC `xp_parse_text_lines t` (cases "option")) THEN
    REWRITE_TAC[xp_obind] THEN
    STRUCT_CASES_TAC (ISPEC `xp_parse_text_lines rs` (cases "option")) THEN
    REWRITE_TAC[xp_obind; APPEND_ASSOC]]);;

let XP_CONTAINS_OF_SUBLINES = prove
 (`!pre block post prog pblock.
     xp_parse_text_lines (APPEND pre (APPEND block post)) = SOME prog /\
     xp_parse_text_lines block = SOME pblock ==>
     x64_contains pblock prog`,
  REPEAT GEN_TAC THEN REWRITE_TAC[XP_PARSE_LINES_APPEND] THEN STRIP_TAC THEN
  POP_ASSUM (fun hb -> POP_ASSUM MP_TAC THEN REWRITE_TAC[hb]) THEN
  STRUCT_CASES_TAC (ISPEC `xp_parse_text_lines pre` (cases "option")) THEN
  REWRITE_TAC[xp_obind; distinctness "option"] THEN
  STRUCT_CASES_TAC (ISPEC `xp_parse_text_lines post` (cases "option")) THEN
  REWRITE_TAC[xp_obind; distinctness "option"; injectivity "option"] THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[x64_contains] THEN MAP_EVERY EXISTS_TAC [`a:x64_dir list`; `a':x64_dir list`] THEN
  REFL_TAC);;

(* Literal lines from unmodified con-agua-hol-light/artifact/checker.s (SHA-256 87089d5c...):
   Lines 21813-21816:
     ca_start:
     movq $6253472382992, %rax
     cmpq %rax, %r9
     jb ca_drv_decline
   Lines 21844-21847:
     ca_drv_decline:
     movq $0, %rax
     movq $1, %rdx
     ret *)
let ca_start_lines = new_definition
 `ca_start_lines =
   [[99;97;95;115;116;97;114;116;58];
    [109;111;118;113;32;36;54;50;53;51;52;55;50;51;56;50;57;57;50;44;32;37;114;97;120];
    [99;109;112;113;32;37;114;97;120;44;32;37;114;57];
    [106;98;32;99;97;95;100;114;118;95;100;101;99;108;105;110;101]]`;;

let ca_decline_lines = new_definition
 `ca_decline_lines =
   [[99;97;95;100;114;118;95;100;101;99;108;105;110;101;58];
    [109;111;118;113;32;36;48;44;32;37;114;97;120];
    [109;111;118;113;32;36;49;44;32;37;114;100;120];
    [114;101;116]]`;;

let xp_list_eq_nil = prove
 (`(([] : A list) = [] <=> T) /\
   (!h t. ([] : A list) = CONS h t <=> F) /\
   (!h t. CONS h t = ([] : A list) <=> F) /\
   (!h1 t1 h2 t2. CONS (h1:A) t1 = CONS h2 t2 <=> (h1 = h2 /\ t1 = t2))`,
  REWRITE_TAC[NOT_CONS_NIL; injectivity "list"]);;

let xp_bool_rw = prove
 (`((if T then (a:A) else b) = a) /\
   ((if F then (a:A) else b) = b) /\
   ((T /\ p) <=> p) /\ ((F /\ p) <=> F) /\ ((p /\ T) <=> p) /\ ((p /\ F) <=> F) /\
   ((T \/ p) <=> T) /\ ((F \/ p) <=> p) /\ ((p \/ T) <=> T) /\ ((p \/ F) <=> p) /\
   (~T <=> F) /\ (~F <=> T)`,
  REWRITE_TAC[]);;

let xp_match_list = prove
 (`!f g.
     (match ([] : A list) with [] -> (f : B) | CONS h t -> g h t) = f /\
     (!h t. (match CONS (h:A) t with [] -> (f : B) | CONS x y -> g x y) = g h t)`,
  REWRITE_TAC[]);;

let xp_match_opt = prove
 (`!f g.
     (match (NONE : A option) with NONE -> (f : B) | SOME a -> g a) = f /\
     (!a. (match SOME (a:A) with NONE -> (f : B) | SOME x -> g x) = g a)`,
  REWRITE_TAC[]);;

(* Pure kernel call-by-value / lazy-branch conversion:
   precomputes rewrite net once, skips numerals in O(1), and never unfolds untaken branches. *)
let XP_EVAL_CONV =
  let bool_conv = GEN_REWRITE_CONV I [xp_bool_rw] in
  let top_rewr =
    GEN_REWRITE_CONV I
      [xp_bool_rw; xp_list_eq_nil; FST; SND; APPEND;
       xp_obind; xp_omap; xp_strip; xp_starts; xp_break_at;
       xp_split_args; xp_split_args_aux; xp_split_comma; xp_strip_last;
       xp_name; xp_is_name; xp_all_chars; xp_initial; xp_subsequent;
       xp_alpha; xp_between; xp_word_imm; xp_decimal; xp_digits;
       xp_two; xp_one; xp_binop; xp_shiftop;
       WORD64_HALF; WORD64_MOD; CA_DRIVER_NEED; LBL_CA_START; LBL_CA_DRV_DECLINE;
       ca_start_block; ca_decline_block; ca_start_lines; ca_decline_lines;
       xp_parse_text_lines; xp_parse_text_line; xp_instr;
       xp_reg64; xp_scale; xp_mem; xp_rm; xp_opnd; xp_count; xp_cc] in
  let match_conv = REWRITE_CONV [] in
  let is_arith_head f =
    is_const f &&
    match fst (dest_const f) with
    | "=" | "<" | "<=" | "+" | "-" | "*" | "EXP" | "DIV" | "MOD" | "SUC" -> true
    | _ -> false in
  let rec eval tm =
    if is_numeral tm || is_var tm || is_abs tm then REFL tm
    else
    let f, args = strip_comb tm in
    if is_const f && fst (dest_const f) = "COND" && List.length args = 3 then
      let c, t1, t2 = match args with [c; t1; t2] -> c, t1, t2 | _ -> assert false in
      let thc = eval c in
      let c' = rand (concl thc) in
      let th1 = AP_THM (AP_THM (AP_TERM f thc) t1) t2 in
      if c' = `T` || c' = `F` then
        let th2 = bool_conv (rand (concl th1)) in
        TRANS (TRANS th1 th2) (eval (rand (concl th2)))
      else th1
    else if is_const f && fst (dest_const f) = "/\\" && List.length args = 2 then
      let a, b = match args with [a; b] -> a, b | _ -> assert false in
      let tha = eval a in
      let th1 = AP_THM (AP_TERM f tha) b in
      let a' = rand (concl tha) in
      if a' = `F` then TRANS th1 (bool_conv (rand (concl th1)))
      else if a' = `T` then
        let th2 = bool_conv (rand (concl th1)) in
        TRANS (TRANS th1 th2) (eval (rand (concl th2)))
      else th1
    else if is_const f && fst (dest_const f) = "\\/" && List.length args = 2 then
      let a, b = match args with [a; b] -> a, b | _ -> assert false in
      let tha = eval a in
      let th1 = AP_THM (AP_TERM f tha) b in
      let a' = rand (concl tha) in
      if a' = `T` then TRANS th1 (bool_conv (rand (concl th1)))
      else if a' = `F` then
        let th2 = bool_conv (rand (concl th1)) in
        TRANS (TRANS th1 th2) (eval (rand (concl th2)))
      else th1
    else if is_const f && fst (dest_const f) = "LET" && List.length args = 2 then
      let fn, arg = match args with [fn; arg] -> fn, arg | _ -> assert false in
      let tharg = eval arg in
      let th1 = MK_COMB (REFL (mk_comb (f, fn)), tharg) in
      let th2 = (REWR_CONV LET_DEF THENC BETA_CONV THENC TRY_CONV (REWR_CONV LET_END_DEF)) (rand (concl th1)) in
      TRANS (TRANS th1 th2) (eval (rand (concl th2)))
    else if is_const f && fst (dest_const f) = "LET_END" && List.length args = 1 then
      let th1 = REWR_CONV LET_END_DEF tm in
      TRANS th1 (eval (rand (concl th1)))
    else if is_comb tm && is_abs (rator tm) then
      let tharg = eval (rand tm) in
      let th1 = AP_TERM (rator tm) tharg in
      let th2 = BETA_CONV (rand (concl th1)) in
      TRANS (TRANS th1 th2) (eval (rand (concl th2)))
    else if is_const f && fst (dest_const f) = "_MATCH" && List.length args = 2 then
      let scrut, pat = match args with [s; p] -> s, p | _ -> assert false in
      let ths = eval scrut in
      let th1 = AP_THM (AP_TERM f ths) pat in
      let th2 = match_conv (rand (concl th1)) in
      let tm2 = rand (concl th2) in
      if tm2 = tm then TRANS th1 th2
      else TRANS (TRANS th1 th2) (eval tm2)
    else
      let th_sub =
        if is_comb tm then
          let l, r = dest_comb tm in
          MK_COMB (eval l, eval r)
        else REFL tm in
      let tm' = rand (concl th_sub) in
      let f', _ = strip_comb tm' in
      let th_step =
        try top_rewr tm'
        with Failure _ ->
          if is_arith_head f' then (try NUM_REDUCE_CONV tm' with Failure _ -> REFL tm')
          else REFL tm' in
      let tm'' = rand (concl th_step) in
      if tm'' = tm' then TRANS th_sub th_step
      else TRANS (TRANS th_sub th_step) (eval tm'')
  in
  eval;;

let XP_EVAL_TAC =
  CONV_TAC (LAND_CONV XP_EVAL_CONV THENC RAND_CONV XP_EVAL_CONV) THEN REFL_TAC;;

let XP_PARSE_CA_START_LINES = prove
 (`xp_parse_text_lines ca_start_lines = SOME ca_start_block`,
  XP_EVAL_TAC);;

let XP_PARSE_CA_DECLINE_LINES = prove
 (`xp_parse_text_lines ca_decline_lines = SOME ca_decline_block`,
  XP_EVAL_TAC);;

(* End-to-end concrete theorem over parsed assembly text from checker.s:
   Any parsed assembly text containing the literal `ca_start` and `ca_drv_decline`
   blocks of `checker.s` declines any region smaller than 6,253,472,382,992 bytes,
   returning (RAX, RDX) = (0, 1) to `ra` with callee-saved registers & memory intact. *)
let X64_PARSED_CHECKER_DECLINES_SMALL_REGION = prove
 (`!text prog addrOf exe d ra pre1 post1 pre2 post2.
     xp_parse_text_lines text = SOME prog /\
     text = APPEND pre1 (APPEND ca_start_lines post1) /\
     text = APPEND pre2 (APPEND ca_decline_lines post2) /\
     x64_host prog addrOf exe /\
     U64 (x64_regs d R9) < CA_DRIVER_NEED /\
     x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME ra ==>
     x64_ev exe (x64_decline_result d ra) (MK_x64_state d (x64_labels exe LBL_CA_START))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_DRIVER_DECLINES_SMALL_REGION THEN
  MAP_EVERY EXISTS_TAC [`prog:x64_dir list`; `addrOf:num->word64`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC XP_CONTAINS_OF_SUBLINES THEN
    MAP_EVERY EXISTS_TAC [`pre1:(num list) list`; `ca_start_lines`; `post1:(num list) list`] THEN
    ASM_REWRITE_TAC[XP_PARSE_CA_START_LINES] THEN
    FIRST_X_ASSUM (fun h -> FIRST_X_ASSUM (fun h2 -> REWRITE_TAC[GSYM h2; h])) THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC XP_CONTAINS_OF_SUBLINES THEN
    MAP_EVERY EXISTS_TAC [`pre2:(num list) list`; `ca_decline_lines`; `post2:(num list) list`] THEN
    ASM_REWRITE_TAC[XP_PARSE_CA_DECLINE_LINES] THEN
    ASM_MESON_TAC[]]);;

let x64_parse_theorems = [
  "XP_PARSE_LINES_APPEND", XP_PARSE_LINES_APPEND;
  "XP_CONTAINS_OF_SUBLINES", XP_CONTAINS_OF_SUBLINES;
  "XP_PARSE_CA_START_LINES", XP_PARSE_CA_START_LINES;
  "XP_PARSE_CA_DECLINE_LINES", XP_PARSE_CA_DECLINE_LINES;
  "X64_PARSED_CHECKER_DECLINES_SMALL_REGION", X64_PARSED_CHECKER_DECLINES_SMALL_REGION];;

let () =
  assert (List.length (axioms ()) = 3);
  List.iter (fun (name, th) ->
    if hyp th <> [] || frees (concl th) <> [] then failwith ("Nonclosed x64_parse theorem: " ^ name);
    Printf.printf "[X64 PARSE VERIFIED] %s\n%!" name)
    x64_parse_theorems;;
