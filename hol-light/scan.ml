(* Complete upstream record grammar, over byte lists.  This module is
   independent of the checker and introduces no axioms. *)
let scan_result_INDUCT, scan_result_RECURSION = define_type
  "scan_result = ScanOK A (num list) | ScanError num (num list)";;
let scan_step_INDUCT, scan_step_RECURSION = define_type
  "scan_step = ScanDone (A scan_result) | ScanMore (num list) B";;
let scan_value_INDUCT, scan_value_RECURSION = define_type
  "scan_value = ScanNat num | ScanStr (num list) | ScanBool bool
              | ScanList (scan_value list) | ScanObject ((num # scan_value) list)
              | ScanUnit";;
let scan_result_map = new_recursive_definition scan_result_RECURSION
  `(!f x r. scan_result_map f (ScanOK x r) = ScanOK (f x) r) /\
   (!f t r. scan_result_map f (ScanError t r) = ScanError t r)`;;
let scan_runloop = new_recursive_definition num_RECURSION
  `(!step l st. scan_runloop step 0 l st = ScanError 18 l) /\
   (!step n l st. scan_runloop step (SUC n) l st =
     match step l st with
     | ScanDone r -> r
     | ScanMore rest st' -> if LENGTH rest < LENGTH l
       then scan_runloop step n rest st' else ScanError 18 l)`;;
let scan_run = new_definition
  `scan_run step l st = scan_runloop step (SUC (LENGTH l)) l st`;;
let scan_ws = new_definition `scan_ws c <=> c = 32 \/ c = 9 \/ c = 13`;;
let scan_digit = new_definition `scan_digit c <=> 48 <= c /\ c <= 57`;;
let scan_drop = new_recursive_definition list_RECURSION
  `(!p. scan_drop p [] = []) /\
   (!p c r. scan_drop p (CONS c r) = if p c then scan_drop p r else CONS c r)`;;
let scan_take = new_recursive_definition list_RECURSION
  `(!p. scan_take p [] = []) /\
   (!p c r. scan_take p (CONS c r) = if p c then CONS c (scan_take p r) else [])`;;
let scan_digits = new_recursive_definition list_RECURSION
  `(!a. scan_digits [] a = a) /\
   (!c r a. scan_digits (CONS c r) a = scan_digits r (10*a+(c-48)))`;;
let scan_num = new_definition
  `scan_num l = let ds = scan_take scan_digit l in
    if ds = [] \/ (HD ds = 48 /\ ~(LENGTH ds = 1)) then NONE
    else SOME (scan_digits ds 0,scan_drop scan_digit l)`;;
let scan_nat = new_definition
  `scan_nat l = match scan_num l with NONE -> ScanError 9 l
     | SOME (n,r) -> ScanOK (ScanNat n) r`;;
let scan_strip = new_recursive_definition list_RECURSION
  `(!l. scan_strip [] l = SOME l) /\
   (!c p l. scan_strip (CONS c p) l =
     match l with [] -> NONE | CONS d r -> if c = d then scan_strip p r else NONE)`;;
let scan_bool = new_definition
  `scan_bool l = match scan_strip [116;114;117;101] l with
    | SOME r -> ScanOK (ScanBool T) r
    | NONE -> match scan_strip [102;97;108;115;101] l with
       | SOME r -> ScanOK (ScanBool F) r | NONE -> ScanError 11 l`;;
let scan_body_step = new_definition
  `scan_body_step l acc = match l with
    | [] -> ScanDone (ScanError 10 l)
    | CONS c r -> if c = 34 then ScanDone (ScanOK (REVERSE acc) r)
      else if c = 92 then (match r with [] -> ScanDone (ScanError 10 l)
        | CONS d rest -> if d < 32 then ScanDone (ScanError 10 l)
          else ScanMore rest (CONS d (CONS c acc)))
      else if c < 32 then ScanDone (ScanError 10 l)
      else ScanMore r (CONS c acc)`;;
let scan_body = new_definition `scan_body l = scan_run scan_body_step l []`;;
let scan_range = new_definition `scan_range lo hi c <=> lo <= c /\ c <= hi`;;
let scan_cont = new_definition `scan_cont c <=> scan_range 128 191 c`;;
let scan_utf8_step = new_definition
  `scan_utf8_step l acc = match l with
  | [] -> ScanDone (ScanOK (REVERSE acc) [])
  | CONS a r -> if a < 128 then ScanMore r (CONS a acc) else
    if scan_range 194 223 a then (match r with
      | CONS b rest -> if scan_cont b then ScanMore rest (CONS ((a-192)*64+b-128) acc)
        else ScanDone (ScanError 13 l) | _ -> ScanDone (ScanError 13 l)) else
    if scan_range 224 239 a then (match r with
      | CONS b (CONS c rest) ->
        if (if a = 224 then scan_range 160 191 b else
            if a = 237 then scan_range 128 159 b else scan_cont b) /\ scan_cont c
        then ScanMore rest (CONS ((a-224)*4096+(b-128)*64+c-128) acc)
        else ScanDone (ScanError 13 l) | _ -> ScanDone (ScanError 13 l)) else
    if scan_range 240 244 a then (match r with
      | CONS b (CONS c (CONS d rest)) ->
        if (if a = 240 then scan_range 144 191 b else
            if a = 244 then scan_range 128 143 b else scan_cont b) /\ scan_cont c /\ scan_cont d
        then ScanMore rest (CONS ((a-240)*262144+(b-128)*4096+(c-128)*64+d-128) acc)
        else ScanDone (ScanError 13 l) | _ -> ScanDone (ScanError 13 l)) else ScanDone (ScanError 13 l)`;;
let scan_utf8 = new_definition `scan_utf8 l = scan_run scan_utf8_step l []`;;
let scan_utf8_valid = new_definition
 `scan_utf8_valid l <=> match scan_utf8 l with ScanOK cs rest -> rest = [] | ScanError tag rest -> F`;;
let SCAN_UTF8_VALID = prove
 (`!l. scan_utf8_valid l <=> ?cs. scan_utf8 l = ScanOK cs []`,
  GEN_TAC THEN MP_TAC(ISPEC `scan_utf8 l` (cases "scan_result")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[scan_utf8_valid; injectivity "scan_result"; distinctness "scan_result"] THEN MESON_TAC[]);;
let scan_utf8of = new_definition
  `scan_utf8of n = if n < 128 then [n] else if n < 2048 then [192+n DIV 64;128+n MOD 64]
    else if n < 65536 then [224+n DIV 4096;128+(n DIV 64) MOD 64;128+n MOD 64]
    else [240+n DIV 262144;128+(n DIV 4096) MOD 64;128+(n DIV 64) MOD 64;128+n MOD 64]`;;
let scan_hex = new_definition
  `scan_hex c = if scan_range 48 57 c then SOME (c-48) else
    if scan_range 65 70 c then SOME (c-55) else
    if scan_range 97 102 c then SOME (c-87) else NONE`;;
let scan_hex4 = new_definition
  `scan_hex4 a b c d = match scan_hex a,scan_hex b,scan_hex c,scan_hex d with
    | SOME a',SOME b',SOME c',SOME d' -> SOME (a'*4096+b'*256+c'*16+d')
    | _ -> NONE`;;
let scan_simple_escape = new_definition
  `scan_simple_escape c = if c = 34 \/ c = 92 \/ c = 47 then SOME c
    else if c = 98 then SOME 8 else if c = 102 then SOME 12
    else if c = 110 then SOME 10 else if c = 114 then SOME 13
    else if c = 116 then SOME 9 else NONE`;;
let scan_unescape_step = new_definition
  `scan_unescape_step l acc = match l with
  | [] -> ScanDone (ScanOK (REVERSE acc) [])
  | CONS c r -> if ~(c = 92) then ScanMore r (CONS c acc) else
    (match r with
    | CONS d rest -> (match scan_simple_escape d with
      | SOME x -> ScanMore rest (CONS x acc)
      | NONE -> if d = 117 then (match rest with
        | CONS a (CONS b (CONS c (CONS d r'))) -> (match scan_hex4 a b c d with
          | NONE -> ScanDone (ScanError 12 l)
          | SOME v -> if v < 55296 \/ 57344 <= v then ScanMore r' (APPEND (REVERSE (scan_utf8of v)) acc)
            else if 56320 <= v then ScanMore r' (APPEND [189;191;239] acc)
            else (match r' with
              | CONS x (CONS y (CONS a' (CONS b' (CONS c' (CONS d' tail))))) ->
                if x = 92 /\ y = 117 /\ (a' = 68 \/ a' = 100) then
                  (match scan_hex4 a' b' c' d' with
                  | SOME w -> if 56320 <= w then ScanMore tail
                    (APPEND (REVERSE (scan_utf8of (65536+(v-55296)*1024+w-56320))) acc)
                    else ScanMore r' (APPEND [189;191;239] acc)
                  | NONE -> ScanMore r' (APPEND [189;191;239] acc))
                else ScanMore r' (APPEND [189;191;239] acc)
              | _ -> ScanMore r' (APPEND [189;191;239] acc)))
        | _ -> ScanDone (ScanError 12 l)) else ScanDone (ScanError 12 l))
    | _ -> ScanDone (ScanError 12 l))`;;
let scan_unescape = new_definition `scan_unescape l = scan_run scan_unescape_step l []`;;
let scan_string = new_definition
  `scan_string l = match l with
  | CONS c r -> if c = 34 then (match scan_body r with
    | ScanError t suffix -> ScanError 10 l
    | ScanOK body rest -> if MEM 92 body then (match scan_unescape body with
      | ScanOK decoded suffix -> if scan_utf8_valid decoded then ScanOK (ScanStr decoded) rest else ScanError 12 l
      | ScanError t suffix -> ScanError 12 l)
      else if scan_utf8_valid body then ScanOK (ScanStr body) rest else ScanError 13 l)
    else ScanError 10 l
  | [] -> ScanError 10 l`;;
let scan_quoted_nat = new_definition
  `scan_quoted_nat l = match l with CONS c r -> if c = 34 then
    (let ds = scan_take scan_digit r in match scan_drop scan_digit r with
      | CONS q rest -> if ~(ds = []) /\ q = 34 then ScanOK (ScanNat (scan_digits ds 0)) rest else ScanError 16 l
      | [] -> ScanError 16 l) else ScanError 16 l | [] -> ScanError 16 l`;;
let scan_key_step = new_definition
  `scan_key_step l acc = match l with [] -> ScanDone (ScanError 1 l)
  | CONS c r -> if c = 34 then ScanDone (ScanOK (REVERSE acc) r)
    else if c < 32 \/ c = 92 then ScanDone (ScanError 1 l)
    else ScanMore r (CONS c acc)`;;
let scan_key = new_definition `scan_key l = scan_run scan_key_step l []`;;
let scan_colon = new_definition
  `scan_colon l = match scan_drop scan_ws l with CONS c r ->
    if c = 58 then SOME (scan_drop scan_ws r) else NONE | [] -> NONE`;;
let scan_list_step = new_definition
  `scan_list_step start item l (acc,want) = match l with
  | [] -> ScanDone (ScanError 4 [])
  | CONS c rest -> if scan_ws c then ScanMore rest (acc,want)
    else if c = 93 then if want /\ ~(acc = []) then ScanDone (ScanError 4 l)
      else ScanDone (ScanOK (ScanList (REVERSE acc)) rest)
    else if c = 44 then if want then ScanDone (ScanError 4 l) else ScanMore rest (acc,T)
    else if start c then if ~want then ScanDone (ScanError 4 l) else
      (match item l with ScanError t r -> ScanDone (ScanError t r)
       | ScanOK x r -> ScanMore r (CONS x acc,F)) else ScanDone (ScanError 4 l)`;;
let scan_list = new_definition
  `scan_list start item l = match l with CONS c r -> if c = 91
     then scan_run (scan_list_step start item) r ([],T) else ScanError 4 l
     | [] -> ScanError 4 l`;;
let scan_nat_list = new_definition `scan_nat_list = scan_list scan_digit scan_nat`;;
let scan_lookup = new_recursive_definition list_RECURSION
  `(!k. scan_lookup [] k = NONE) /\
   (!kv rest k. scan_lookup (CONS kv rest) k =
      if FST kv = k then SOME (SND kv) else scan_lookup rest k)`;;
let scan_keys = new_definition
  `scan_keys = [([97;108;108],1);([97;112;112],2);([97;114;103],3);([97;120;105;111;109],4);([98;105;110;100;101;114;73;110;102;111],5);([98;111;100;121],6);([98;118;97;114],7);([99;105;100;120],8);([99;111;110;115;116],9);([99;116;111;114],10);([99;116;111;114;115],11);([100;101;102],12);([102;110],13);([102;111;114;97;108;108;69],14);([104;105;110;116;115],15);([105],16);([105;100;120],17);([105;101],18);([105;108],19);([105;109;97;120],20);([105;110],21);([105;110;100;117;99;116],22);([105;110;100;117;99;116;105;118;101],23);([105;115;82;101;99],24);([105;115;82;101;102;108;101;120;105;118;101],25);([105;115;85;110;115;97;102;101],26);([107],27);([107;105;110;100],28);([108;97;109],29);([108;101;116;69],30);([108;101;118;101;108;80;97;114;97;109;115],31);([109;97;120],32);([109;101;116;97],33);([110;97;109;101],34);([110;97;116;86;97;108],35);([110;102;105;101;108;100;115],36);([110;111;110;100;101;112],37);([110;117;109],38);([110;117;109;70;105;101;108;100;115],39);([110;117;109;73;110;100;105;99;101;115],40);([110;117;109;77;105;110;111;114;115],41);([110;117;109;77;111;116;105;118;101;115],42);([110;117;109;78;101;115;116;101;100],43);([110;117;109;80;97;114;97;109;115],44);([111;112;97;113;117;101],45);([112;97;114;97;109],46);([112;114;101],47);([112;114;111;106],48);([113;117;111;116],49);([114;101;99;115],50);([114;101;103;117;108;97;114],51);([114;104;115],52);([114;117;108;101;115],53);([115;97;102;101;116;121],54);([115;111;114;116],55);([115;116;114],56);([115;116;114;86;97;108],57);([115;116;114;117;99;116],58);([115;117;99;99],59);([116;104;109],60);([116;121;112;101],61);([116;121;112;101;78;97;109;101],62);([116;121;112;101;115],63);([117;115],64);([118;97;108;117;101],65)]`;;
let scan_key_id = new_definition `scan_key_id s = match scan_lookup scan_keys s with SOME k -> k | NONE -> 0`;;
let sk_all = new_definition `sk_all = 1`;;
let sk_app = new_definition `sk_app = 2`;;
let sk_arg = new_definition `sk_arg = 3`;;
let sk_axiom = new_definition `sk_axiom = 4`;;
let sk_binderInfo = new_definition `sk_binderInfo = 5`;;
let sk_body = new_definition `sk_body = 6`;;
let sk_bvar = new_definition `sk_bvar = 7`;;
let sk_cidx = new_definition `sk_cidx = 8`;;
let sk_const = new_definition `sk_const = 9`;;
let sk_ctor = new_definition `sk_ctor = 10`;;
let sk_ctors = new_definition `sk_ctors = 11`;;
let sk_def = new_definition `sk_def = 12`;;
let sk_fn = new_definition `sk_fn = 13`;;
let sk_forallE = new_definition `sk_forallE = 14`;;
let sk_hints = new_definition `sk_hints = 15`;;
let sk_i = new_definition `sk_i = 16`;;
let sk_idx = new_definition `sk_idx = 17`;;
let sk_ie = new_definition `sk_ie = 18`;;
let sk_il = new_definition `sk_il = 19`;;
let sk_imax = new_definition `sk_imax = 20`;;
let sk_in = new_definition `sk_in = 21`;;
let sk_induct = new_definition `sk_induct = 22`;;
let sk_inductive = new_definition `sk_inductive = 23`;;
let sk_isRec = new_definition `sk_isRec = 24`;;
let sk_isReflexive = new_definition `sk_isReflexive = 25`;;
let sk_isUnsafe = new_definition `sk_isUnsafe = 26`;;
let sk_k = new_definition `sk_k = 27`;;
let sk_kind = new_definition `sk_kind = 28`;;
let sk_lam = new_definition `sk_lam = 29`;;
let sk_letE = new_definition `sk_letE = 30`;;
let sk_levelParams = new_definition `sk_levelParams = 31`;;
let sk_max = new_definition `sk_max = 32`;;
let sk_meta = new_definition `sk_meta = 33`;;
let sk_name = new_definition `sk_name = 34`;;
let sk_natVal = new_definition `sk_natVal = 35`;;
let sk_nfields = new_definition `sk_nfields = 36`;;
let sk_nondep = new_definition `sk_nondep = 37`;;
let sk_num = new_definition `sk_num = 38`;;
let sk_numFields = new_definition `sk_numFields = 39`;;
let sk_numIndices = new_definition `sk_numIndices = 40`;;
let sk_numMinors = new_definition `sk_numMinors = 41`;;
let sk_numMotives = new_definition `sk_numMotives = 42`;;
let sk_numNested = new_definition `sk_numNested = 43`;;
let sk_numParams = new_definition `sk_numParams = 44`;;
let sk_opaque = new_definition `sk_opaque = 45`;;
let sk_param = new_definition `sk_param = 46`;;
let sk_pre = new_definition `sk_pre = 47`;;
let sk_proj = new_definition `sk_proj = 48`;;
let sk_quot = new_definition `sk_quot = 49`;;
let sk_recs = new_definition `sk_recs = 50`;;
let sk_regular = new_definition `sk_regular = 51`;;
let sk_rhs = new_definition `sk_rhs = 52`;;
let sk_rules = new_definition `sk_rules = 53`;;
let sk_safety = new_definition `sk_safety = 54`;;
let sk_sort = new_definition `sk_sort = 55`;;
let sk_str = new_definition `sk_str = 56`;;
let sk_strVal = new_definition `sk_strVal = 57`;;
let sk_struct = new_definition `sk_struct = 58`;;
let sk_succ = new_definition `sk_succ = 59`;;
let sk_thm = new_definition `sk_thm = 60`;;
let sk_type = new_definition `sk_type = 61`;;
let sk_typeName = new_definition `sk_typeName = 62`;;
let sk_types = new_definition `sk_types = 63`;;
let sk_us = new_definition `sk_us = 64`;;
let sk_value = new_definition `sk_value = 65`;;
let scan_obj_step = new_definition
  `scan_obj_step fields required l (want,seen,acc) = match l with
  | [] -> ScanDone (ScanError 3 [])
  | CONS c rest -> if scan_ws c then ScanMore rest (want,seen,acc)
    else if c = 125 then if want /\ ~(seen = []) then ScanDone (ScanError 1 l)
      else if ~(ALL (\k. MEM k seen) required) then ScanDone (ScanError 7 l)
      else ScanDone (ScanOK (ScanObject (REVERSE acc)) rest)
    else if c = 44 then if want then ScanDone (ScanError 1 l) else ScanMore rest (T,seen,acc)
    else if c = 34 then if ~want then ScanDone (ScanError 3 l) else
      (match scan_key rest with ScanError t r -> ScanDone (ScanError 1 l)
       | ScanOK key r1 -> match scan_colon r1 with NONE -> ScanDone (ScanError 2 l)
       | SOME lv -> let k = scan_key_id key in
         match scan_lookup fields k with NONE -> ScanDone (ScanError 5 l)
         | SOME scan -> if MEM k seen then ScanDone (ScanError 6 l)
           else match scan lv with ScanError t r -> ScanDone (ScanError t r)
           | ScanOK value r -> ScanMore r (F,CONS k seen,CONS (k,value) acc))
    else ScanDone (ScanError 3 l)`;;
let scan_object = new_definition
  `scan_object fields required l = match l with CONS c rest -> if c = 123 then
    scan_run (scan_obj_step fields required) rest (T,[],[]) else ScanError 0 l
    | [] -> ScanError 0 l`;;
let scan_binder = new_definition
  `scan_binder l = match scan_strip [34;100;101;102;97;117;108;116;34] l with SOME r -> ScanOK ScanUnit r | NONE ->
    match scan_strip [34;105;109;112;108;105;99;105;116;34] l with SOME r -> ScanOK ScanUnit r | NONE ->
    match scan_strip [34;115;116;114;105;99;116;73;109;112;108;105;99;105;116;34] l with SOME r -> ScanOK ScanUnit r | NONE ->
    match scan_strip [34;105;110;115;116;73;109;112;108;105;99;105;116;34] l with SOME r -> ScanOK ScanUnit r | NONE -> ScanError 14 l`;;
let scan_hints = new_definition
  `scan_hints l = match l with
  | CONS c r -> if c = 34 then
      (match scan_strip [97;98;98;114;101;118;34] r with SOME rest -> ScanOK (ScanStr [97;98;98;114;101;118]) rest | NONE ->
       match scan_strip [111;112;97;113;117;101;34] r with SOME rest -> ScanOK (ScanStr [111;112;97;113;117;101]) rest | NONE -> ScanError 15 l)
    else if c = 123 then
      (let p = scan_drop scan_ws r in match p with
       | CONS q p' -> if q = 34 then
         (match scan_key p' with ScanError t suffix -> ScanError 15 p
         | ScanOK key r1 -> if scan_key_id key = sk_regular then
           (match scan_colon r1 with NONE -> ScanError 2 p | SOME lv ->
             match scan_num lv with NONE -> ScanError 9 lv | SOME (n,r2) ->
             let p2 = scan_drop scan_ws r2 in match p2 with
             | CONS close rest -> if close = 125 then ScanOK (ScanNat n) rest else ScanError 3 p2
             | [] -> ScanError 3 p2) else ScanError 15 p) else ScanError 15 l
       | [] -> ScanError 15 l) else ScanError 15 l
  | [] -> ScanError 15 l`;;
let scan_braced_step = new_definition
  `scan_braced_step l depth = match l with [] -> ScanDone (ScanError 0 l)
  | CONS c r -> if c = 34 then (match scan_body r with
      ScanError t suffix -> ScanDone (ScanError 0 l) | ScanOK x rest -> ScanMore rest depth)
    else if c = 10 then ScanDone (ScanError 0 l)
    else if c = 123 \/ c = 91 then ScanMore r (SUC depth)
    else if c = 125 \/ c = 93 then if depth = 0 then ScanDone (ScanOK ScanUnit r)
      else ScanMore r (depth-1)
    else ScanMore r depth`;;
let scan_header = new_definition
  `scan_header l = match l with CONS c rest -> if c = 123 then
    (match scan_run scan_braced_step rest 0 with ScanOK x r -> ScanOK ScanUnit r
     | ScanError t r -> ScanError 0 l) else ScanError 0 l | [] -> ScanError 0 l`;;
let scan_level_pair = new_definition
  `scan_level_pair l = match scan_nat_list l with ScanError t r -> ScanError t r
    | ScanOK value r -> match value with ScanList xs -> if LENGTH xs = 2 then ScanOK value r else ScanError 4 l
      | _ -> ScanError 4 l`;;
let scan_str_name = new_definition
  `scan_str_name = scan_object [(sk_pre,scan_nat);(sk_str,scan_string)] [sk_pre;sk_str]`;;
let scan_num_name = new_definition
  `scan_num_name = scan_object [(sk_i,scan_nat);(sk_pre,scan_nat)] [sk_i;sk_pre]`;;
let scan_app = new_definition
  `scan_app = scan_object [(sk_arg,scan_nat);(sk_fn,scan_nat)] [sk_arg;sk_fn]`;;
let scan_binder_expr = new_definition
  `scan_binder_expr = scan_object [(sk_binderInfo,scan_binder);(sk_body,scan_nat);(sk_name,scan_nat);(sk_type,scan_nat)] [sk_binderInfo;sk_body;sk_name;sk_type]`;;
let scan_let_expr = new_definition
  `scan_let_expr = scan_object [(sk_body,scan_nat);(sk_name,scan_nat);(sk_nondep,scan_bool);(sk_type,scan_nat);(sk_value,scan_nat)] [sk_body;sk_name;sk_type;sk_value]`;;
let scan_proj = new_definition
  `scan_proj = scan_object [(sk_idx,scan_nat);(sk_struct,scan_nat);(sk_typeName,scan_nat)] [sk_idx;sk_struct;sk_typeName]`;;
let scan_const = new_definition
  `scan_const = scan_object [(sk_name,scan_nat);(sk_us,scan_nat_list)] [sk_name;sk_us]`;;
let scan_rule = new_definition
  `scan_rule = scan_object [(sk_ctor,scan_nat);(sk_nfields,scan_nat);(sk_rhs,scan_nat)] [sk_ctor;sk_nfields;sk_rhs]`;;
let scan_rules = new_definition `scan_rules = scan_list (\c. c = 123) scan_rule`;;
let scan_ind_rec = new_definition
  `scan_ind_rec = scan_object [(sk_all,scan_nat_list);(sk_isUnsafe,scan_bool);(sk_k,scan_bool);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_numIndices,scan_nat);(sk_numMinors,scan_nat);(sk_numMotives,scan_nat);(sk_numParams,scan_nat);(sk_rules,scan_rules);(sk_type,scan_nat)] [sk_isUnsafe;sk_k;sk_levelParams;sk_name;sk_numIndices;sk_numMinors;sk_numMotives;sk_numParams;sk_rules;sk_type]`;;
let scan_ind_recs = new_definition `scan_ind_recs = scan_list (\c. c = 123) scan_ind_rec`;;
let scan_ind_type = new_definition
  `scan_ind_type = scan_object [(sk_all,scan_nat_list);(sk_ctors,scan_nat_list);(sk_isRec,scan_bool);(sk_isReflexive,scan_bool);(sk_isUnsafe,scan_bool);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_numIndices,scan_nat);(sk_numNested,scan_nat);(sk_numParams,scan_nat);(sk_type,scan_nat)] [sk_ctors;sk_isRec;sk_isReflexive;sk_isUnsafe;sk_levelParams;sk_name;sk_numIndices;sk_numNested;sk_numParams;sk_type]`;;
let scan_ind_types = new_definition `scan_ind_types = scan_list (\c. c = 123) scan_ind_type`;;
let scan_ind_ctor = new_definition
  `scan_ind_ctor = scan_object [(sk_cidx,scan_nat);(sk_induct,scan_nat);(sk_isUnsafe,scan_bool);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_numFields,scan_nat);(sk_numParams,scan_nat);(sk_type,scan_nat)] [sk_isUnsafe;sk_levelParams;sk_name;sk_numFields;sk_numParams;sk_type]`;;
let scan_ind_ctors = new_definition `scan_ind_ctors = scan_list (\c. c = 123) scan_ind_ctor`;;
let scan_axiom = new_definition
  `scan_axiom = scan_object [(sk_isUnsafe,scan_bool);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_type,scan_nat)] [sk_isUnsafe;sk_levelParams;sk_name;sk_type]`;;
let scan_def = new_definition
  `scan_def = scan_object [(sk_all,scan_nat_list);(sk_hints,scan_hints);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_safety,scan_string);(sk_type,scan_nat);(sk_value,scan_nat)] [sk_levelParams;sk_name;sk_safety;sk_type;sk_value]`;;
let scan_thm = new_definition
  `scan_thm = scan_object [(sk_all,scan_nat_list);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_type,scan_nat);(sk_value,scan_nat)] [sk_levelParams;sk_name;sk_type;sk_value]`;;
let scan_opaque = new_definition
  `scan_opaque = scan_object [(sk_all,scan_nat_list);(sk_isUnsafe,scan_bool);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_type,scan_nat);(sk_value,scan_nat)] [sk_isUnsafe;sk_levelParams;sk_name;sk_type;sk_value]`;;
let scan_quot = new_definition
  `scan_quot = scan_object [(sk_kind,scan_string);(sk_levelParams,scan_nat_list);(sk_name,scan_nat);(sk_type,scan_nat)] [sk_kind;sk_levelParams;sk_name;sk_type]`;;
let scan_inductive = new_definition
  `scan_inductive = scan_object [(sk_all,scan_nat_list);(sk_ctors,scan_ind_ctors);(sk_isUnsafe,scan_bool);(sk_recs,scan_ind_recs);(sk_types,scan_ind_types)] [sk_ctors;sk_recs;sk_types]`;;
let full_line_INDUCT, full_line_RECURSION = define_type
  "full_line = FullIndexed num num num scan_value | FullDeclaration num scan_value | FullHeader | FullBlank";;
let scan_payloads = new_definition
  `scan_payloads = [(sk_bvar,scan_nat);(sk_sort,scan_nat);(sk_succ,scan_nat);(sk_param,scan_nat);
    (sk_max,scan_level_pair);(sk_imax,scan_level_pair);(sk_str,scan_str_name);(sk_num,scan_num_name);
    (sk_app,scan_app);(sk_lam,scan_binder_expr);(sk_forallE,scan_binder_expr);(sk_letE,scan_let_expr);
    (sk_const,scan_const);(sk_proj,scan_proj);(sk_natVal,scan_quoted_nat);(sk_strVal,scan_string);
    (sk_axiom,scan_axiom);(sk_def,scan_def);(sk_thm,scan_thm);(sk_opaque,scan_opaque);
    (sk_quot,scan_quot);(sk_inductive,scan_inductive);(sk_meta,scan_header)]`;;
let scan_line_finish = new_definition
  `scan_line_finish l rest idx payload = match payload with NONE -> ScanError 7 l
  | SOME (tag,value) -> match idx with
    | SOME (kind,i) -> if
        (kind = sk_in /\ MEM tag [sk_str;sk_num]) \/
        (kind = sk_il /\ MEM tag [sk_succ;sk_max;sk_imax;sk_param]) \/
        (kind = sk_ie /\ MEM tag [sk_bvar;sk_sort;sk_const;sk_app;sk_lam;sk_forallE;sk_letE;sk_proj;sk_natVal;sk_strVal])
      then ScanOK (FullIndexed kind i tag value) rest else ScanError 8 l
    | NONE -> if tag = sk_meta then ScanOK FullHeader rest else
      if MEM tag [sk_axiom;sk_def;sk_thm;sk_opaque;sk_quot;sk_inductive]
      then ScanOK (FullDeclaration tag value) rest else ScanError 8 l`;;
let scan_line_step = new_definition
  `scan_line_step l (want,idx,payload) = match l with
  | [] -> ScanDone (ScanError 3 [])
  | CONS c rest -> if scan_ws c then ScanMore rest (want,idx,payload)
    else if c = 125 then if want /\ (~(idx = NONE) \/ ~(payload = NONE)) then ScanDone (ScanError 1 l)
      else ScanDone (scan_line_finish l rest idx payload)
    else if c = 44 then if want then ScanDone (ScanError 1 l) else ScanMore rest (T,idx,payload)
    else if c = 34 then if ~want then ScanDone (ScanError 3 l) else
      (match scan_key rest with ScanError t suffix -> ScanDone (ScanError 1 l)
      | ScanOK key r1 -> match scan_colon r1 with NONE -> ScanDone (ScanError 2 l)
      | SOME lv -> let k = scan_key_id key in
        if MEM k [sk_in;sk_il;sk_ie] then if ~(idx = NONE) then ScanDone (ScanError 6 l)
          else (match scan_num lv with NONE -> ScanDone (ScanError 9 lv)
            | SOME (n,r) -> ScanMore r (F,SOME (k,n),payload))
        else match scan_lookup scan_payloads k with NONE -> ScanDone (ScanError 5 l)
          | SOME scan -> if ~(payload = NONE) then ScanDone (ScanError 6 l)
            else match scan lv with ScanError t suffix -> ScanDone (ScanError t suffix)
            | ScanOK value r -> ScanMore r (F,idx,SOME (k,value)))
    else ScanDone (ScanError 3 l)`;;
let scan_line = new_definition
  `scan_line l = match scan_drop scan_ws l with
  | [] -> ScanOK (FullBlank,NONE) []
  | CONS c rest -> if c = 10 then ScanOK (FullBlank,SOME rest) rest
    else if c = 123 then (match scan_run scan_line_step rest (T,NONE,NONE) with
      | ScanError t suffix -> ScanError t suffix
      | ScanOK value l2 -> match scan_drop scan_ws l2 with
        | [] -> ScanOK (value,NONE) []
        | CONS n r -> if n = 10 then ScanOK (value,SOME r) r else ScanError 17 (CONS n r))
    else ScanError 0 (CONS c rest)`;;
let scan_record = new_definition
  `scan_record l = match scan_line l with
  | ScanError t rest -> ScanError t rest
  | ScanOK (r,next) rest -> if next = NONE then ScanOK r rest else ScanError 17 rest`;;
let () = Printf.printf "[SCAN] proving loop bound\n%!";;
let SCAN_RUN_SUFFICIENT = prove
 (`!fuel step (l:num list) (st:B) extra.
    LENGTH l < fuel ==>
    (scan_runloop step fuel l st : A scan_result) = scan_runloop step (fuel+extra) l st`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LT];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES; scan_runloop] THEN
    MP_TAC(ISPEC `(step:num list->B->(A,B)scan_step) l st` (cases "scan_step")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH (l:num list)` THEN
    ASM_REWRITE_TAC[GSYM LT_SUC_LE]]);;
let SCAN_RUN_BOUND = prove
 (`!step (l:num list) (st:B) fuel.
    LENGTH l < fuel ==> (scan_runloop step fuel l st : A scan_result) = scan_run step l st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[scan_run] THEN
  SUBGOAL_THEN `fuel = SUC (LENGTH (l:num list)) + (fuel - SUC (LENGTH l))` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUB_ADD THEN ASM_REWRITE_TAC[LE_SUC_LT];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SCAN_RUN_SUFFICIENT THEN REWRITE_TAC[LT]]);;
let () = Printf.printf "[SCAN] proving loop unfolding\n%!";;
let SCAN_RUN_UNFOLD = prove
 (`!step (l:num list) (st:B).
    (scan_run step l st : A scan_result) =
    (match step l st with ScanDone r -> r | ScanMore rest st' ->
      if LENGTH rest < LENGTH l then scan_run step rest st' else ScanError 18 l)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [scan_run] THEN REWRITE_TAC[scan_runloop] THEN
  MP_TAC(ISPEC `(step:num list->B->(A,B)scan_step) l st` (cases "scan_step")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SCAN_RUN_BOUND THEN ASM_REWRITE_TAC[]);;
let SCAN_LOOKUP_SWAP = prove
 (`!a b x y (rest:(num#A)list) k. ~(a = b) ==>
    scan_lookup (CONS (a,x) (CONS (b,y) rest)) k =
    scan_lookup (CONS (b,y) (CONS (a,x) rest)) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[scan_lookup; FST; SND] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SCAN] complete record grammar loaded; loop fuel invariance verified\n%!";;
