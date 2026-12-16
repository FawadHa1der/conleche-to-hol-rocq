"""Reversible proof scripts for cached equality and the knot in rows 134–137.

Three identical old tactics include a distinct unchanged anchor. The existing
lexer pass still checks the observer text against the original sources.
"""

TACTICS = {
    'Source_indexed_fast_prop': (
        '1b29357f0141567892577f88481ca254b3f6202a0013772c3d574b448c58725d',
        [
            # SOURCE_INDEXED_UNWRAP_ID_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookup ->
    SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN SPEC_TAC(`fuel:num`,`fuel:num`) THEN
    INDUCT_TAC THEN GEN_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_UNWRAP_ID_DEFS;SOURCE_UNWRAP_ID_DEFS;lookup]))''',
             br'''
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_UNWRAP_ID_DEFS;SOURCE_UNWRAP_ID_DEFS] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[])'''),
            # SOURCE_INDEXED_PEEL_PIS_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookup ->
    SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN GEN_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_PEEL_PIS_W;SOURCE_PEEL_PIS_W;
      MATCH_MP SOURCE_INDEXED_UNWRAP_ID_EQ lookup]))''',
             br'''
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_PEEL_PIS_W;SOURCE_PEEL_PIS_W;SOURCE_INDEXED_UNWRAP_ID_EQ] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[])'''),
            # SOURCE_INDEXED_HEAD_TYPE_PW_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookup ->
    REWRITE_TAC[SOURCE_INDEXED_HEAD_TYPE_PW;SOURCE_HEAD_TYPE_PW;lookup;
      MATCH_MP SOURCE_INDEXED_PEEL_PIS_EQ lookup]))''',
             br'''
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_HEAD_TYPE_PW;SOURCE_HEAD_TYPE_PW;SOURCE_INDEXED_PEEL_PIS_EQ])'''),
            # SOURCE_INDEXED_TYPE_SORT_GO_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookup ->
    SPEC_TAC(`d:num`,`d:num`) THEN SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN
    MATCH_MP_TAC expr_INDUCT THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_TYPE_SORT_PW_GO;SOURCE_TYPE_SORT_PW_GO;
      MATCH_MP SOURCE_INDEXED_HEAD_TYPE_PW_EQ lookup]))''',
             br'''
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_TYPE_SORT_PW_GO;SOURCE_TYPE_SORT_PW_GO;SOURCE_INDEXED_HEAD_TYPE_PW_EQ])'''),
            # SOURCE_INDEXED_TYPE_SORT_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookup ->
    REWRITE_TAC[SOURCE_INDEXED_TYPE_SORT_PW;SOURCE_TYPE_SORT_PW;
      MATCH_MP SOURCE_INDEXED_TYPE_SORT_GO_EQ lookup]))''',
             br'''
  SIMP_TAC[SOURCE_INDEXED_TYPE_SORT_PW;SOURCE_TYPE_SORT_PW;SOURCE_INDEXED_TYPE_SORT_GO_EQ])'''),
            # SOURCE_INDEXED_PROJECTION_PW_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookups ->
    REWRITE_TAC[GSYM(SPEC_ALL(CONJUNCT2 lookups));SOURCE_INDEXED_FIND_PROJ;
      MATCH_MP SOURCE_INDEXED_TYPE_SORT_EQ (CONJUNCT1 lookups)]) THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFindTable fe sn` (cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_BIND] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_TABLE_ENTRY;SOURCE_PE_NUMFIELDS])''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_findProj env sn i=source_optionBind(source_indexedFindTable fe sn)
   (\tbl.if i<source_tableNumFields tbl then SOME(source_tableEntry tbl i)else NONE)`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_FIND_PROJ];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFindTable fe sn`(cases "option")) THEN
  ASM_SIMP_TAC[SOURCE_OPTION_BIND;SOURCE_INDEXED_TYPE_SORT_EQ;SOURCE_TABLE_ENTRY;SOURCE_PE_NUMFIELDS] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]))'''),
            # SOURCE_INDEXED_HEAD_PROOF_PW_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookups ->
    STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_INDEXED_HEAD_PROOF_PW;SOURCE_HEAD_PROOF_PW;
      MATCH_MP SOURCE_INDEXED_PROJECTION_PW_EQ lookups] THEN
    REWRITE_TAC[CONJUNCT1 lookups;
      MATCH_MP SOURCE_INDEXED_TYPE_SORT_EQ (CONJUNCT1 lookups)]))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_HEAD_PROOF_PW;SOURCE_HEAD_PROOF_PW;
   SOURCE_INDEXED_TYPE_SORT_EQ;SOURCE_INDEXED_PROJECTION_PW_EQ])'''),
            # SOURCE_INDEXED_PROOF_PW_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookups ->
    SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN MATCH_MP_TAC expr_INDUCT THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_PROOF_PW;
      SOURCE_PROOF_PW;MATCH_MP SOURCE_INDEXED_HEAD_PROOF_PW_EQ lookups]))''',
             br'''
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_PROOF_PW;SOURCE_PROOF_PW;SOURCE_INDEXED_HEAD_PROOF_PW_EQ])'''),
            # SOURCE_INDEXED_FAST_PROOF_EQ
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun lookups ->
    REWRITE_TAC[SOURCE_INDEXED_NOT_PROOF_FAST;SOURCE_NOT_PROOF_FAST;
      SOURCE_INDEXED_IS_PROOF_FAST;SOURCE_IS_PROOF_FAST;
      MATCH_MP SOURCE_INDEXED_PROOF_PW_EQ lookups]))''',
             br'''
  SIMP_TAC[SOURCE_INDEXED_NOT_PROOF_FAST;SOURCE_NOT_PROOF_FAST;
   SOURCE_INDEXED_IS_PROOF_FAST;SOURCE_IS_PROOF_FAST;SOURCE_INDEXED_PROOF_PW_EQ])'''),
            # SOURCE_INDEXED_PROJECTION_NOT_POSITIVE
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_IS_PROOF_FAST;SOURCE_INDEXED_PROOF_PW;
   SOURCE_INDEXED_HEAD_PROOF_PW] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFindTable fe sn`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
  source_refinement_match_case_tac THEN REWRITE_TAC[distinctness "option"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_IS_PROOF_FAST;SOURCE_INDEXED_PROOF_PW;
   SOURCE_INDEXED_HEAD_PROOF_PW] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFindTable fe sn`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[distinctness "option";injectivity "option"]))'''),
        ],
    ),
    'Source_cached_proposition_equality': (
        '503467bd1e9e0438909cd2db04f5c5e6bfe74433888a6338e7aced9f99debcda',
        [
            # SOURCE_KNOT_PROP_IRREL_MONOTONE
            (br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MAP_EVERY X_GEN_TAC [`fuel:num`;`larger:num`;`value:bool`] THEN
  DISCH_THEN(fun hyp ->
    let calls = SPECL [`mode:source_mode`;`env:kenv`]
      (MATCH_MP SOURCE_KNOT_FUEL_REFINES (CONJUNCT1 hyp)) in
    let step = MP (SPECL [`env:kenv`;`source_pureKnot mode fuel`;
      `source_pureKnot mode larger`;`d:num`;`a:kexpr`;`b:kexpr`]
      SOURCE_PROP_IRREL_REFINES) calls in
    ACCEPT_TAC(MP (SPEC `value:bool` (REWRITE_RULE[SOURCE_RESULT_REFINES] step))
      (CONJUNCT2 hyp))))''',
             br'''
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_PROP_IRREL_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES])'''),
            # SOURCE_CACHED_PROP_IRREL_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun hyp ->
    let lookups = CONJ (CONJUNCT1 hyp) (CONJUNCT1(CONJUNCT2 hyp)) in
    MP_TAC(CONJUNCT2(CONJUNCT2 hyp)) THEN
    REWRITE_TAC[SOURCE_CACHED_PROP_IRREL;SOURCE_PROP_IRREL;
      MATCH_MP SOURCE_INDEXED_FAST_PROOF_EQ lookups]) THEN
  MAP_EVERY BOOL_CASES_TAC
   [`source_notProofFast env a`;`source_notProofFast env b`;
    `source_isProofFast env a`;`source_isProofFast env b`] THEN
  REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
  FIRST [MATCH_ACCEPT_TAC SOURCE_CACHED_PROOF_IRREL_SIMULATION;
         DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[]] THEN
  (fun (asl,w) -> failwith("SOURCE_CACHED_PROP_IRREL_SIMULATION: "^
    String.concat " | " (map (string_of_term o concl o snd) asl)^" |- "^string_of_term w)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!e.source_indexedNotProofFast fe e=source_notProofFast env e) /\
   (!e.source_indexedIsProofFast fe e=source_isProofFast env e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_FAST_PROOF_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PROP_IRREL]) THEN
  REWRITE_TAC[SOURCE_PROP_IRREL] THEN
  ASM_CASES_TAC `source_notProofFast env a \/ source_notProofFast env b` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS_PURE];ALL_TAC] THEN
  ASM_CASES_TAC `source_isProofFast env a /\ source_isProofFast env b` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS_PURE;SOURCE_CACHED_PROOF_IRREL_SIMULATION])'''),
        ],
    ),
    'Source_cached_equality_body': (
        '6a52bdc1f06c4929800f16b081d2e5de7c03d8590467b731d96971799c970ab1',
        [
            # SOURCE_CACHED_DEFEQ_STUCK_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k run =
    let bind = BETA_RULE (GEN_REWRITE_RULE I [SOURCE_CACHED_BIND_RUN] run) in
    X_CHOOSE_THEN x (X_CHOOSE_THEN y (fun pair ->
      let head,tail = CONJ_PAIR pair in k head tail)) bind in
  (* Every successful call on the selected path can use the sum of
     all its fuel witnesses. Lift each success by monotonicity. *)
  let rec bounds = function
    | [] -> failwith "empty equality trace"
    | [n] -> n,[SPEC n LE_REFL]
    | n::ns ->
      let total,le = bounds ns in
      let left = SPECL [n;total] LE_ADD and right = SPECL [n;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV
      [SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_DEFEQ_LIST_MONOTONE;
       SOURCE_KNOT_ETA_CERT_MONOTONE;SOURCE_KNOT_STRUCTURAL_MONOTONE] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect rules ns calls = function
    | [] ->
      let total,le = bounds ns in
      EXISTS_TAC total THEN REWRITE_TAC
        (SOURCE_DEFEQ_STUCK::SOURCE_BIND_INR::(rules @ map2 lift calls le))
    | run::runs ->
      let n = genvar `:num` in
      X_CHOOSE_THEN n (fun ev -> collect rules (n::ns) ((run,ev)::calls) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS]run) in
  let finish rules runs ok =
    CONJ_TAC THENL [ACCEPT_TAC ok;ALL_TAC] THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN collect rules [] [] runs in
  let pure rules runs ok result =
    let answer,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]result) in
    REWRITE_TAC[answer;state] THEN
    if runs = [] then
      REWRITE_TAC(SOURCE_DEFEQ_STUCK::SOURCE_BIND_INR::SOURCE_FUEL_RUNS_PURE::ok::rules)
    else finish rules runs ok in
  let split ty tm k =
    STRUCT_CASES_THEN (fun eq -> ASSUME_TAC eq THEN k eq) (ISPEC tm (cases ty)) in
  let tag th = fst(dest_const(fst(strip_comb(rand(concl th))))) in
  let arg i th = List.nth (snd(strip_comb(rand(concl th)))) i in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let supported = MATCH_MP SOURCE_INDEXED_STR_SUPPORTED_EQ (f 0) in
    let compare eqs branch =
      let left = REWRITE_RULE eqs (f 4) and right = REWRITE_RULE eqs (f 5) in
      let run = REWRITE_RULE(SOURCE_CACHED_DEFEQ_STUCK::supported::eqs) (f 6) in
      let other rules runs ok tail =
        let post,result = CONJ_PAIR(call SOURCE_CACHED_STUCK_IRREL_SIMULATION
          [f 0;f 1;f 2;ok;left;right;tail]) in
        finish rules (result::runs) post in
      let guard k =
        let test = fst(dest_cond(rator(lhand(concl run)))) in
        DISJ_CASES_THEN2
          (fun yes -> k (yes::eqs) (REWRITE_RULE[yes] run))
          (fun no -> other (no::eqs) [] (f 3) (REWRITE_RULE[no] run))
          (SPEC test BOOL_CASES_AX) in
      let test_call rules flag state th facts runs step k =
        take flag state (fun first rest ->
          let ok,progress = CONJ_PAIR(call th (facts @ [first])) in
          let use choice = SUBS[choice]progress::runs in
          DISJ_CASES_THEN2
           (fun yes -> k (use yes) ok (REWRITE_RULE[yes]rest))
           (fun no -> other rules (use no) ok (REWRITE_RULE[no]rest))
           (SPEC flag BOOL_CASES_AX)) step in
      let string_case literal s =
        guard (fun rules check ->
          let frame = MATCH_MP
            (SPECL[mk_comb(`strLitToConstructor`,s);`d:num`]SOURCE_CLOSED_FRAME)
            (SPEC s SOURCE_STR_CTOR_CLOSED) in
          let a,b = if literal then frame,right else left,frame in
          let post,result = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL
            [f 2;f 3;a;b;check]) in
          finish rules [result] post) in
      match branch with
      | "left",s -> string_case true s
      | "right",s -> string_case false s
      | "var",_ -> guard (fun rules -> pure rules [] (f 3))
      | "const",_ ->
          guard (fun rules ->
            take `levels:bool option` `first:source_cached_state` (fun first rest ->
              let eq,ok = CONJ_PAIR(call SOURCE_CACHED_EQUIV_LIST_CORRECT [f 3;first]) in
              take `ul:bool` `second:source_cached_state` (fun check tail ->
                let post,got = CONJ_PAIR(CONJUNCT2(call SOURCE_CACHED_LIFT_FUELED_RUN
                  [ok;REWRITE_RULE[eq]check])) in
                let use choice = SUBS[choice]got::rules in
                DISJ_CASES_THEN2
                 (fun yes -> pure (use yes) [] post (REWRITE_RULE[yes]tail))
                 (fun no -> other (use no) [] post (REWRITE_RULE[no]tail))
                 (SPEC `ul:bool` BOOL_CASES_AX)) rest))
      | "app",_ ->
          guard (fun rules step ->
            let fa,aa = CONJ_PAIR(MATCH_MP SOURCE_EQUALITY_SPINE_FRAMES left)
            and fb,ab = CONJ_PAIR(MATCH_MP SOURCE_EQUALITY_SPINE_FRAMES right) in
            test_call rules `eh:bool` `first:source_cached_state` SOURCE_CACHED_DEFEQ_RUN_LOCAL
              [f 2;f 3;fa;fb] [] step
              (fun runs ok tail -> test_call rules `es:bool` `second:source_cached_state`
                SOURCE_CACHED_DEFEQ_LIST_SIMULATION [f 2;ok;aa;ab] runs tail (pure rules)))
      | "lam",_ | "rev",_ ->
          let a,b = if fst branch = "lam" then left,right else right,left in
          test_call eqs `ok:bool` `first:source_cached_state` SOURCE_CACHED_ETA_SIMULATION
            [f 2;f 3;a;b] [] run (pure eqs)
      | _ -> other eqs [] (f 3) run in
    split "kexpr" `a:kexpr` (fun left -> split "kexpr" `b:kexpr` (fun right ->
      let eqs = [left;right] in
      let simple tag = compare eqs (tag,`T`) in
      (* Nested patterns inspect only the literal, function head and levels. *)
      let string_case literal app side =
        split "kliteral" (arg 0 literal) (fun kind ->
          let extra = kind::eqs in
          if tag kind <> "LitStr" then compare extra ("other",`T`)
          else split "kexpr" (arg 0 app) (fun head ->
            let more = head::extra in
            if tag head <> "EConst" then compare more ("other",`T`)
            else STRUCT_CASES_THEN (fun us ->
              let branch = if rand(concl us)=`[]:klevel list` then side else "other" in
              compare (us::more) (branch,arg 0 kind))
              (ISPEC (arg 1 head) list_CASES))) in
      match tag left,tag right with
      | "ELit","EApp" -> string_case left right "left"
      | "EApp","ELit" -> string_case right left "right"
      | "EFVar","EFVar" -> simple "var"
      | "EConst","EConst" -> simple "const"
      | "EApp","EApp" -> simple "app"
      | "ELam",_ -> simple "lam"
      | _,"ELam" -> simple "rev"
      | _ -> simple "other"))))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedStrSupported fe=source_strLitSupported env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_STR_SUPPORTED_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d(getAppFn a) /\ ALL(source_frame d)(getAppArgs a) /\
   source_frame d(getAppFn b) /\ ALL(source_frame d)(getAppArgs b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_EQUALITY_SPINE_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `!s.source_frame d(strLitToConstructor s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STR_CTOR_CLOSED;SOURCE_CLOSED_FRAME];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_STUCK]) THEN
  REWRITE_TAC[SOURCE_DEFEQ_STUCK] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_KNOT_ETA_CERT_MONOTONE;
   SOURCE_KNOT_STRUCTURAL_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_CACHED_STUCK_IRREL_SIMULATION;
   SOURCE_CACHED_ETA_SIMULATION;SOURCE_CACHED_DEFEQ_LIST_SIMULATION;
   SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_DEFEQ_LIST_MONOTONE;
   SOURCE_KNOT_ETA_CERT_MONOTONE;SOURCE_KNOT_STRUCTURAL_MONOTONE;SOURCE_BIND_INR])'''),
            # SOURCE_CACHED_DEFEQ_BODY_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k run =
    let bind = BETA_RULE (GEN_REWRITE_RULE I [SOURCE_CACHED_BIND_RUN] run) in
    X_CHOOSE_THEN x (X_CHOOSE_THEN y (fun pair ->
      let head,tail = CONJ_PAIR pair in k head tail)) bind in
  let core = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoCore cheap` SOURCE_KNOT_UNARY_FAMILY_MONOTONE) in
  (* Every successful call on the selected path can use the sum of
     all its fuel witnesses. Lift each success by monotonicity. *)
  let rec bounds = function
    | [] -> failwith "empty equality trace"
    | [n] -> n,[SPEC n LE_REFL]
    | n::ns ->
      let total,le = bounds ns in
      let left = SPECL [n;total] LE_ADD and right = SPECL [n;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV
      [SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE;SOURCE_KNOT_QUICK_MONOTONE;
       SOURCE_KNOT_PROP_IRREL_MONOTONE;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
       SOURCE_KNOT_BINARY_FAMILY_MONOTONE;core] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect rules ns calls = function
    | [] ->
      let total,le = bounds ns in
      EXISTS_TAC total THEN REWRITE_TAC
        (SOURCE_DEFEQ_BODY::SOURCE_BIND_INR::(rules @ map2 lift calls le))
    | run::runs ->
      let n = genvar `:num` in
      X_CHOOSE_THEN n (fun ev -> collect rules (n::ns) ((run,ev)::calls) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS]run) in
  let finish rules runs ok =
    CONJ_TAC THENL [ACCEPT_TAC ok;ALL_TAC] THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN collect rules [] [] runs in
  let pure rules runs ok result =
    let answer,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]result) in
    REWRITE_TAC[answer;state] THEN
    if runs = [] then
      REWRITE_TAC(SOURCE_DEFEQ_BODY::SOURCE_BIND_INR::SOURCE_FUEL_RUNS_PURE::ok::rules)
    else finish rules runs ok in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let choose guard yes no rules runs ok tail =
      let branch k flag = k (flag::rules) runs ok (REWRITE_RULE[flag]tail) in
      DISJ_CASES_THEN2 (branch yes) (branch no) (SPEC guard BOOL_CASES_AX) in
    let end_with th facts rules runs ok tail =
      let post,last = CONJ_PAIR(call th (facts ok @ [tail])) in
      finish rules (last::runs) post in
    let stuck a b = end_with SOURCE_CACHED_DEFEQ_STUCK_SIMULATION
      (fun ok -> [f 1;f 2;f 3;ok;a;b]) in
    let defeq a b = end_with SOURCE_CACHED_DEFEQ_RUN_LOCAL
      (fun ok -> [f 3;ok;a;b]) in
    let flag key state th facts k rules runs ok =
      take key state (fun first more ->
        let post,progress = CONJ_PAIR(call th (facts ok @ [first])) in
        let step cont choice =
          cont rules (SUBS[choice]progress::runs) post (REWRITE_RULE[choice]more) in
        DISJ_CASES_THEN2 (step pure) (step k) (SPEC key BOOL_CASES_AX)) in
    let normalize expr state frame k runs ok =
      take expr state (fun first tail ->
        let post,more = CONJ_PAIR(call SOURCE_CACHED_CORE_RUN_LOCAL
          [f 3;ok;frame;first]) in
        let out,progress = CONJ_PAIR more in k out (progress::runs) post tail) in
    let pair left right s t a b k rules runs ok =
      normalize left s a (fun fa -> normalize right t b (fun fb -> k fa fb rules)) runs ok in
    let quick q state a b k rules runs ok =
      take q state (fun quick rest ->
        let post,progress = CONJ_PAIR(call SOURCE_CACHED_QUICK_SIMULATION
          [f 3;ok;a;b;quick]) in
        let step cont choice =
          cont rules (SUBS[choice]progress::runs) post (REWRITE_RULE[choice]rest) in
        DISJ_CASES_THEN2 (step k) (X_CHOOSE_THEN `v:bool` (step pure))
          (ISPEC q (cases "option"))) in
    (* A non-cheap retry acts on the state after both normalization calls,
       even when their results agree with the original stuck pair. *)
    let projection a b =
      let again x y = choose `a2:kexpr=a1 /\ b2:kexpr=b1` (stuck a b) (defeq x y) in
      let retry = pair `a2:kexpr` `b2:kexpr` `ca:source_cached_state` `cb:source_cached_state`
        a b again in
      let remaining = choose `~source_headIsProj a1 /\ ~source_headIsProj b1`
        (stuck a b) retry in
      flag `pp:bool` `after_pp:source_cached_state` SOURCE_CACHED_PROJ_PAIR_SIMULATION
        (fun ok -> [f 0;f 1;f 2;f 3;ok;a;b]) remaining in
    let reduction a b rules runs ok =
      take `answer:source_lazy_result` `after_delta:source_cached_state` (fun step tail ->
        let post,more = CONJ_PAIR(call SOURCE_CACHED_LAZY_DELTA_SIMULATION
          [f 0;f 1;f 3;ok;a;b;step]) in
        let frames,progress = CONJ_PAIR more in
        let branch cont choice =
          cont rules (SUBS[choice]progress::runs) post (REWRITE_RULE[choice]tail) in
        let retry choice =
          let fa,fb = CONJ_PAIR(MATCH_MP frames choice) in
          branch (projection fa fb) choice in
        DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:bool` (branch pure))
          (X_CHOOSE_THEN `a1:kexpr` (X_CHOOSE_THEN `b1:kexpr` retry))
          (ISPEC `answer:source_lazy_result` (cases "source_lazy_result"))) in
    let later a b = quick `q0:bool option` `after_q0:source_cached_state` a b (reduction a b) in
    let cheap = pair `a0:kexpr` `b0:kexpr` `first:source_cached_state` `second:source_cached_state`
      (f 5) (f 6) later in
    let prop = flag `irrel:bool` `after_prop:source_cached_state`
      SOURCE_CACHED_PROP_IRREL_SIMULATION
      (fun ok -> [f 1;f 2;f 3;ok;f 5;f 6]) cheap in
    let early = quick `q:bool option` `after_q:source_cached_state` (f 5) (f 6) prop in
    let start eq = REWRITE_RULE[SOURCE_CACHED_DEFEQ_BODY;eq] (f 7) in
    let equal eq = pure [eq] [] (f 4) (start eq) in
    let different neq =
      let enabled yes =
        flag `bt:bool` `after_bt:source_cached_state` SOURCE_CACHED_BOOL_TRUE_SIMULATION
          (fun ok -> [f 3;ok;f 5]) early [neq;yes] [] (f 4)
          (REWRITE_RULE[yes](start neq)) in
      let disabled no =
        take `bt:bool` `after_bt:source_cached_state` (fun read tail ->
          let skip = REWRITE_RULE[SOURCE_CACHED_PURE_RUN]read in
          early [neq;no] [] (f 4) (REWRITE_RULE[skip]tail))
          (REWRITE_RULE[no](start neq)) in
      DISJ_CASES_THEN2 enabled disabled
        (SPEC `source_isBoolTrue b /\ (source_eagerMode mode \/ source_fvarRange a=0)`
          BOOL_CASES_AX) in
    DISJ_CASES_THEN2 equal different (SPEC `a:kexpr=b` EXCLUDED_MIDDLE)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a:kexpr=b` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_BODY;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DEFEQ_BODY;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_BODY;SOURCE_CACHED_BIND_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_DEFEQ_BODY] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE;
   SOURCE_KNOT_QUICK_MONOTONE;SOURCE_KNOT_PROP_IRREL_MONOTONE;
   SOURCE_KNOT_LAZY_LOOPS_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_BOOL_TRUE_SIMULATION;SOURCE_CACHED_QUICK_SIMULATION;
   SOURCE_CACHED_PROP_IRREL_SIMULATION;SOURCE_CACHED_CORE_RUN_LOCAL;
   SOURCE_CACHED_LAZY_DELTA_SIMULATION;SOURCE_CACHED_PROJ_PAIR_SIMULATION;
   SOURCE_CACHED_DEFEQ_STUCK_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE;SOURCE_KNOT_QUICK_MONOTONE;
   SOURCE_KNOT_PROP_IRREL_MONOTONE;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE])'''),
            # SOURCE_CACHED_DEFEQ_MEMO_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let memo = SPECL [`mode:source_mode`;`env:kenv`;`source_cachedDefeqBody mode r fe`;
      `d:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:bool`;`next:source_cached_state`]
      SOURCE_CACHED_MEMO_BINARY_FROM_BODY in
    let body = REPEAT GEN_TAC THEN DISCH_THEN(fun run ->
      ACCEPT_TAC(REWRITE_RULE[SOURCE_FUEL_RUNS]
        (MATCH_MP SOURCE_CACHED_DEFEQ_BODY_SIMULATION
          (end_itlist CONJ [f 0;f 4;f 5;f 6;f 7;f 8;f 9;run])))) in
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MATCH_MP_TAC memo THEN REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(f 0);ACCEPT_TAC(f 1);ACCEPT_TAC(f 2);ACCEPT_TAC(f 3);
      ACCEPT_TAC(f 7);ACCEPT_TAC(f 8);ACCEPT_TAC(f 9);body;ACCEPT_TAC(f 10)]))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`mode:source_mode`;`env:kenv`;`source_cachedDefeqBody mode r fe`;
   `d:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:bool`;`next:source_cached_state`]
   SOURCE_CACHED_MEMO_BINARY_FROM_BODY) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_BODY_SIMULATION;SOURCE_FUEL_RUNS];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[]])'''),
        ],
    ),
    'Source_actual_cached_knot': (
        '53b451419c63397d2fbdc6bcf494b0067dc7ea52ea6e5278c45cfed7d775b6ea',
        [
            # SOURCE_CACHED_EAGER_MEMO_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let entered = MATCH_MP SOURCE_CACHED_ENTER_EAGER_OK (f 7) in
    X_CHOOSE_THEN `after:source_cached_state` (fun data ->
      let run,restore = CONJ_PAIR data in
      let post,answer = CONJ_PAIR(MATCH_MP SOURCE_CACHED_DEFEQ_MEMO_SIMULATION
        (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5;f 6;entered;f 8;f 9;run])) in
      let left = MATCH_MP SOURCE_CACHED_LEAVE_EAGER_OK (CONJ (f 7) post) in
      REWRITE_TAC[restore;SOURCE_KNOT_EAGER_DEFEQ_IDENTITY] THEN
      ACCEPT_TAC(CONJ left answer)) (REWRITE_RULE[SOURCE_CACHED_WITH_EAGER_RUN](f 10))))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_WITH_EAGER_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK(source_toEager mode)env
   (SND(source_cachedEnterEager(source_eagerMode mode)st))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_ENTER_EAGER_OK];ALL_TAC] THEN
  SUBGOAL_THEN `?after.
   source_cachedMemoBinary(source_cachedDefeqBody(source_toEager mode)r fe)d a b
    (SND(source_cachedEnterEager(source_eagerMode mode)st))=INR(value,after) /\
   next=source_cachedLeaveEager after(FST(source_cachedEnterEager(source_eagerMode mode)st))`
   (X_CHOOSE_THEN `after:source_cached_state` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK(source_toEager mode)env after /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot(source_toEager mode)fuel)env d a b)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_MEMO_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_EAGER_DEFEQ_IDENTITY] THEN
  ASM_MESON_TAC[SOURCE_CACHED_LEAVE_EAGER_OK])'''),
            # SOURCE_ACTUAL_CACHED_KNOT_SIMULATION
            (br'''
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM;
     SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_DEFEQ;
     SOURCE_CACHED_CALL_EAGER;SOURCE_CACHED_THROW;distinctness "sum"] THEN
    MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_CALL_WHNFCORE;
     SOURCE_CACHED_CALL_WHNF;SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_IO;
     SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun scope ->
    let f = List.nth(CONJUNCTS scope) in
    let previous mode = MP (SPECL [mode;`env:kenv`;`fe:source_indexed_env`] ih) scope in
    let normal = previous `mode:source_mode` in
    let eager = previous `source_toEager mode` in
    let unary th lookups =
      REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;
       SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_WHNFCORE;SOURCE_CACHED_CALL_WHNF;
       SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_IO;SOURCE_FUEL_RUNS] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(fun frame ->
        REPEAT GEN_TAC THEN DISCH_THEN(fun call ->
          let ok,run = CONJ_PAIR call in
          ACCEPT_TAC(MATCH_MP th (end_itlist CONJ
            ([f 0;f 1;f 2;f 3;normal] @ lookups @ [ok;frame;run]))))) in
    let binary th sim =
      REPEAT GEN_TAC THEN DISCH_THEN(fun frames ->
        let a,b = CONJ_PAIR frames in
        REPEAT GEN_TAC THEN DISCH_THEN(fun call ->
          let ok,run = CONJ_PAIR call in
          ACCEPT_TAC(MATCH_MP th (end_itlist CONJ
            [f 0;f 1;f 2;f 3;f 4;f 5;sim;ok;a;b;run])))) in
    REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THENL
       [unary SOURCE_CACHED_MEMO_CORE [f 4;f 5];
        unary SOURCE_CACHED_MEMO_WHNF [f 4];
        unary SOURCE_CACHED_MEMO_FULL_INFERENCE [f 4;f 5];
        unary SOURCE_CACHED_MEMO_IO_INFERENCE [f 4;f 5]];
      REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_DEFEQ] THEN
      binary SOURCE_CACHED_DEFEQ_MEMO_SIMULATION normal;
      REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_EAGER] THEN
      binary SOURCE_CACHED_EAGER_MEMO_SIMULATION eager])))''',
             br'''
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM;
     SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_DEFEQ;
     SOURCE_CACHED_CALL_EAGER;SOURCE_CACHED_THROW;distinctness "sum"] THEN
    MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_CALL_WHNFCORE;
     SOURCE_CACHED_CALL_WHNF;SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_IO;
     SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_actualCachedKnot n mode fe)(source_pureKnot mode) /\
   source_cachedCallsSim(source_toEager mode)env
    (source_actualCachedKnot n(source_toEager mode)fe)(source_pureKnot(source_toEager mode))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;
     SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_WHNFCORE;SOURCE_CACHED_CALL_WHNF;
     SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_IO] THEN
    ASM_MESON_TAC[SOURCE_CACHED_MEMO_CORE;SOURCE_CACHED_MEMO_WHNF;
     SOURCE_CACHED_MEMO_FULL_INFERENCE;SOURCE_CACHED_MEMO_IO_INFERENCE;SOURCE_FUEL_RUNS];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;
     SOURCE_CACHED_CALL_DEFEQ] THEN ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_MEMO_SIMULATION];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;
     SOURCE_CACHED_CALL_EAGER] THEN ASM_MESON_TAC[SOURCE_CACHED_EAGER_MEMO_SIMULATION]])'''),
            # SOURCE_ACTUAL_CACHED_UNARY_RUN
            (br'''   ?originalFuel.source_cachedUnaryPure lane(source_pureKnot mode originalFuel)env d e=INR value`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let sim = MP
      (SPECL [`fuel:num`;`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`]
        SOURCE_ACTUAL_CACHED_KNOT_SIMULATION)
      (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5]) in
    let slot = List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_CALLS_SIM]sim)) 0 in
    let step = MP (SPECL [`lane:source_memo_lane`;`d:num`;`e:kexpr`] slot) (f 7) in
    ACCEPT_TAC(MATCH_MP (REWRITE_RULE[SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS]step)
      (CONJ (f 6) (f 8)))))''',
             br'''   ?originalFuel.source_cachedUnaryPure lane(source_pureKnot mode originalFuel)env d e=INR value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_CALLS_SIM;
   SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS])'''),
            # SOURCE_ACTUAL_CACHED_BINARY_RUN
            (br'''   ?originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env d a b=INR value`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let sim = MP
      (SPECL [`fuel:num`;`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`]
        SOURCE_ACTUAL_CACHED_KNOT_SIMULATION)
      (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5]) in
    let slot = List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_CALLS_SIM]sim)) 1 in
    let step = MP (SPECL [`d:num`;`a:kexpr`;`b:kexpr`] slot) (CONJ (f 7) (f 8)) in
    ACCEPT_TAC(MATCH_MP (REWRITE_RULE[SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS]step)
      (CONJ (f 6) (f 9)))))''',
             br'''   ?originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env d a b=INR value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_CALLS_SIM;
   SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS])'''),
            # SOURCE_ACTUAL_CACHED_EAGER_RUN
            (br'''   ?originalFuel.source_call_defeqe(source_pureKnot mode originalFuel)env d a b=INR value`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let sim = MP
      (SPECL [`fuel:num`;`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`]
        SOURCE_ACTUAL_CACHED_KNOT_SIMULATION)
      (end_itlist CONJ [f 0;f 1;f 2;f 3;f 4;f 5]) in
    let slot = List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_CALLS_SIM]sim)) 2 in
    let step = MP (SPECL [`d:num`;`a:kexpr`;`b:kexpr`] slot) (CONJ (f 7) (f 8)) in
    ACCEPT_TAC(MATCH_MP (REWRITE_RULE[SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS]step)
      (CONJ (f 6) (f 9)))))''',
             br'''   ?originalFuel.source_call_defeqe(source_pureKnot mode originalFuel)env d a b=INR value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_CALLS_SIM;
   SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS])'''),
        ],
    ),
}
