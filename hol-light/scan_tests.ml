(* Executable kernel-checked regressions; these are not a source-correspondence proof. *)
let SCAN_RULES = [scan_result_map;scan_runloop;scan_run;scan_ws;scan_digit;scan_drop;scan_take;scan_digits;scan_num;scan_nat;scan_strip;scan_bool;scan_body_step;scan_body;scan_range;scan_cont;scan_utf8_step;scan_utf8;scan_utf8_valid;scan_utf8of;scan_hex;scan_hex4;scan_simple_escape;scan_unescape_step;scan_unescape;scan_string;scan_quoted_nat;scan_key_step;scan_key;scan_colon;scan_list_step;scan_list;scan_nat_list;scan_lookup;scan_keys;scan_key_id;sk_all;sk_app;sk_arg;sk_axiom;sk_binderInfo;sk_body;sk_bvar;sk_cidx;sk_const;sk_ctor;sk_ctors;sk_def;sk_fn;sk_forallE;sk_hints;sk_i;sk_idx;sk_ie;sk_il;sk_imax;sk_in;sk_induct;sk_inductive;sk_isRec;sk_isReflexive;sk_isUnsafe;sk_k;sk_kind;sk_lam;sk_letE;sk_levelParams;sk_max;sk_meta;sk_name;sk_natVal;sk_nfields;sk_nondep;sk_num;sk_numFields;sk_numIndices;sk_numMinors;sk_numMotives;sk_numNested;sk_numParams;sk_opaque;sk_param;sk_pre;sk_proj;sk_quot;sk_recs;sk_regular;sk_rhs;sk_rules;sk_safety;sk_sort;sk_str;sk_strVal;sk_struct;sk_succ;sk_thm;sk_type;sk_typeName;sk_types;sk_us;sk_value;scan_obj_step;scan_object;scan_binder;scan_hints;scan_braced_step;scan_header;scan_level_pair;scan_str_name;scan_num_name;scan_app;scan_binder_expr;scan_let_expr;scan_proj;scan_const;scan_rule;scan_rules;scan_ind_rec;scan_ind_recs;scan_ind_type;scan_ind_types;scan_ind_ctor;scan_ind_ctors;scan_axiom;scan_def;scan_thm;scan_opaque;scan_quot;scan_inductive;scan_payloads;scan_line_finish;scan_line_step;scan_line;scan_record; LET_DEF; LET_END_DEF; LENGTH; REVERSE; APPEND; MEM; ALL; EX; HD; TL;
 FST; SND; ARITH_EQ; ARITH_LT; ARITH_LE; ARITH_ADD; ARITH_MULT; ARITH_SUB; ARITH_SUC; ARITH_PRE; ARITH_ZERO;
 injectivity "list"; distinctness "list"; injectivity "option"; distinctness "option";
 injectivity "scan_result"; distinctness "scan_result"; injectivity "scan_value"; distinctness "scan_value"];;
let scan_success = new_definition
 `scan_success r <=> match r with ScanOK value rest -> T | ScanError tag rest -> F`;;
let SCAN_LOOP_NUM_CONV tm =
  let head,args = strip_comb tm in
  if is_const head && fst(dest_const head) = "scan_runloop" && List.length args = 4 &&
     is_numeral (List.nth args 1) && not (List.nth args 1 = `0`) then
    (RATOR_CONV (RATOR_CONV (RAND_CONV num_CONV)) THENC PURE_REWRITE_CONV[scan_runloop]) tm
  else failwith "SCAN_LOOP_NUM_CONV";;
let SCAN_COMPSET = Compute.basic_compset();;
let () = Compute.add_thms (scan_success::SCAN_RULES) SCAN_COMPSET;;
let () = Compute.set_skip SCAN_COMPSET `COND:bool->A->A->A` (Some 1);;
let () = Compute.add_conv (`scan_runloop:(num list->B->(A,B)scan_step)->num->num list->B->A scan_result`,4,SCAN_LOOP_NUM_CONV) SCAN_COMPSET;;
let () = List.iter (fun c -> Compute.add_conv (c,2,NUM_REDUCE_CONV) SCAN_COMPSET)
 [rator(rator `1 DIV 1`);rator(rator `1 MOD 1`)];;
let SCAN_COMPUTE_TAC = REPEAT (CHANGED_TAC
  (CONV_TAC (Compute.CBV_CONV SCAN_COMPSET) THEN
   REWRITE_TAC[injectivity "list"; distinctness "list"; injectivity "option"; distinctness "option";
     injectivity "scan_result"; distinctness "scan_result"; injectivity "scan_value"; distinctness "scan_value"] THEN
   CONV_TAC NUM_REDUCE_CONV));;
let TEST_FULL_SCAN_NAME = prove
 (`scan_success (scan_record [123;34;105;110;34;58;49;50;44;34;115;116;114;34;58;123;34;112;114;101;34;58;48;44;34;115;116;114;34;58;34;70;97;108;115;101;34;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] name\n%!";;
let TEST_FULL_SCAN_NAME_ORDER = prove
 (`scan_success (scan_record [123;34;115;116;114;34;58;123;34;115;116;114;34;58;34;48;49;34;44;34;112;114;101;34;58;48;125;44;34;105;110;34;58;49;50;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] name_order\n%!";;
let TEST_FULL_SCAN_HEADER = prove
 (`scan_success (scan_record [123;34;109;101;116;97;34;58;123;34;110;101;115;116;101;100;34;58;91;123;34;120;34;58;34;125;92;34;34;125;93;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] header\n%!";;
let TEST_FULL_SCAN_APP = prove
 (`scan_success (scan_record [123;34;105;101;34;58;49;48;44;34;97;112;112;34;58;123;34;97;114;103;34;58;51;44;34;102;110;34;58;50;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] app\n%!";;
let TEST_FULL_SCAN_CONST = prove
 (`scan_success (scan_record [123;34;105;101;34;58;49;48;44;34;99;111;110;115;116;34;58;123;34;110;97;109;101;34;58;49;44;34;117;115;34;58;91;48;44;49;93;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] const\n%!";;
let TEST_FULL_SCAN_IND = prove
 (`scan_success (scan_record [123;34;105;110;100;117;99;116;105;118;101;34;58;123;34;99;116;111;114;115;34;58;91;93;44;34;116;121;112;101;115;34;58;91;93;44;34;114;101;99;115;34;58;91;93;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] ind\n%!";;
let TEST_FULL_SCAN_THM = prove
 (`scan_success (scan_record [123;34;116;104;109;34;58;123;34;110;97;109;101;34;58;49;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;50;93;44;34;116;121;112;101;34;58;52;44;34;118;97;108;117;101;34;58;53;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] thm\n%!";;

let TEST_FULL_SCAN_UTF8 = prove
 (`scan_success (scan_record [123;34;105;110;34;58;52;44;34;115;116;114;34;58;123;34;112;114;101;34;58;48;44;34;115;116;114;34;58;34;104;195;169;108;108;111;34;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] utf8\n%!";;
let TEST_FULL_SCAN_ESCAPE = prove
 (`scan_success (scan_record [123;34;105;110;34;58;52;44;34;115;116;114;34;58;123;34;112;114;101;34;58;48;44;34;115;116;114;34;58;34;92;117;48;48;52;54;97;108;115;101;34;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] escape\n%!";;
let TEST_FULL_SCAN_SURROGATE = prove
 (`scan_success (scan_record [123;34;105;101;34;58;55;44;34;115;116;114;86;97;108;34;58;34;92;117;100;56;51;100;92;117;100;101;48;48;34;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] surrogate\n%!";;
let TEST_FULL_SCAN_SUCC = prove
 (`scan_success (scan_record [123;34;105;108;34;58;50;44;34;115;117;99;99;34;58;48;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] succ\n%!";;
let TEST_FULL_SCAN_IMAX = prove
 (`scan_success (scan_record [123;34;105;108;34;58;50;44;34;105;109;97;120;34;58;91;48;44;49;93;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] imax\n%!";;
let TEST_FULL_SCAN_NUM_NAME = prove
 (`scan_success (scan_record [123;34;105;110;34;58;50;44;34;110;117;109;34;58;123;34;105;34;58;51;52;44;34;112;114;101;34;58;48;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] num_name\n%!";;
let TEST_FULL_SCAN_LAM = prove
 (`scan_success (scan_record [123;34;105;101;34;58;53;44;34;108;97;109;34;58;123;34;116;121;112;101;34;58;49;44;34;110;97;109;101;34;58;57;57;57;44;34;98;111;100;121;34;58;50;44;34;98;105;110;100;101;114;73;110;102;111;34;58;34;105;109;112;108;105;99;105;116;34;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] lam\n%!";;
let TEST_FULL_SCAN_LET = prove
 (`scan_success (scan_record [123;34;105;101;34;58;53;44;34;108;101;116;69;34;58;123;34;116;121;112;101;34;58;49;44;34;110;97;109;101;34;58;57;57;57;44;34;98;111;100;121;34;58;50;44;34;118;97;108;117;101;34;58;51;44;34;110;111;110;100;101;112;34;58;102;97;108;115;101;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] let\n%!";;
let TEST_FULL_SCAN_NAT = prove
 (`scan_success (scan_record [123;34;105;101;34;58;53;44;34;110;97;116;86;97;108;34;58;34;48;48;48;52;53;34;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] nat\n%!";;
let TEST_FULL_SCAN_DEF = prove
 (`scan_success (scan_record [123;34;100;101;102;34;58;123;34;110;97;109;101;34;58;49;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;50;93;44;34;116;121;112;101;34;58;52;44;34;118;97;108;117;101;34;58;53;44;34;115;97;102;101;116;121;34;58;34;115;97;102;101;34;44;34;104;105;110;116;115;34;58;123;34;114;101;103;117;108;97;114;34;58;55;125;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] def\n%!";;
let TEST_FULL_SCAN_AXIOM = prove
 (`scan_success (scan_record [123;34;97;120;105;111;109;34;58;123;34;110;97;109;101;34;58;49;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;93;44;34;116;121;112;101;34;58;52;44;34;105;115;85;110;115;97;102;101;34;58;102;97;108;115;101;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] axiom\n%!";;
let TEST_FULL_SCAN_QUOT = prove
 (`scan_success (scan_record [123;34;113;117;111;116;34;58;123;34;110;97;109;101;34;58;49;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;50;93;44;34;116;121;112;101;34;58;52;44;34;107;105;110;100;34;58;34;108;105;102;116;34;125;125])`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] quot\n%!";;
let scan_error_tag = new_definition `scan_error_tag r = match r with ScanError t rest -> SOME t | ScanOK v rest -> NONE`;;
let () = Compute.add_thms [scan_error_tag] SCAN_COMPSET;;
let TEST_FULL_SCAN_ERROR_LEADING_ZERO = prove
 (`scan_error_tag (scan_record [123;34;105;101;34;58;48;49;44;34;98;118;97;114;34;58;48;125]) = SOME 9`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_leading_zero\n%!";;
let TEST_FULL_SCAN_ERROR_DUPLICATE = prove
 (`scan_error_tag (scan_record [123;34;105;101;34;58;49;44;34;105;101;34;58;50;44;34;98;118;97;114;34;58;48;125]) = SOME 6`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_duplicate\n%!";;
let TEST_FULL_SCAN_ERROR_MIXED = prove
 (`scan_error_tag (scan_record [123;34;105;110;34;58;49;44;34;98;118;97;114;34;58;48;125]) = SOME 8`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_mixed\n%!";;
let TEST_FULL_SCAN_ERROR_TRAILING_COMMA = prove
 (`scan_error_tag (scan_record [123;34;105;101;34;58;49;44;34;98;118;97;114;34;58;48;44;125]) = SOME 1`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_trailing_comma\n%!";;
let TEST_FULL_SCAN_ERROR_UNKNOWN = prove
 (`scan_error_tag (scan_record [123;34;105;101;34;58;49;44;34;111;111;112;115;34;58;48;125]) = SOME 5`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_unknown\n%!";;
let TEST_FULL_SCAN_ERROR_BAD_ESCAPE = prove
 (`scan_error_tag (scan_record [123;34;105;110;34;58;49;44;34;115;116;114;34;58;123;34;112;114;101;34;58;48;44;34;115;116;114;34;58;34;92;120;34;125;125]) = SOME 12`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_bad_escape\n%!";;
let TEST_FULL_SCAN_ERROR_MISSING = prove
 (`scan_error_tag (scan_record [123;34;105;101;34;58;49;125]) = SOME 7`, SCAN_COMPUTE_TAC);;
let () = Printf.printf "[SCAN TEST] error_missing\n%!";;
let () = assert (List.length (axioms ()) = 3);;
