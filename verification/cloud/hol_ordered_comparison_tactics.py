"""Reversible proof scripts for comparison and reduction in rows 128–133.

Each pair replaces just the tactic after a theorem quotation. The existing
lexer pass still checks the observer text against the original sources.
"""

TACTICS = {
    'Source_cached_lambda_equality': (
        '0dd913d198695aec6217aeba6ce4051b7b2b989cfec2c544bf079259288427a6',
        [
            # SOURCE_ORIGINAL_LAMS_INNER_RUN
            (br'''
  let first = `\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b1` and
      second = `\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b2` and
      finish = `\t2 fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)t1 t2` and
      rest = `\t1 fuel.source_bind(source_call_infer(source_pureKnot mode fuel)env(SUC d)b2)
         (\t2.source_call_defeq(source_pureKnot mode fuel)env(SUC d)t1 t2)` in
  let inner th = REWRITE_RULE[SOURCE_KNOT_INFER_FAMILY_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE]
    (BETA_RULE(ISPECL [second;finish] th)) in
  let mono = GEN `t1:kexpr` (inner SOURCE_FUEL_MONOTONE_BIND) in
  let outer th = REWRITE_RULE[SOURCE_KNOT_INFER_FAMILY_MONOTONE;mono] (BETA_RULE(ISPECL [first;rest] th)) in
  let cmp = `\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)b1 b2` and
      cont = `\ok fuel.if ok then if source_verifiedChecks mode then
        source_bind(source_call_infer(source_pureKnot mode fuel)env(SUC d)b1)(\t1.
         source_bind(source_call_infer(source_pureKnot mode fuel)env(SUC d)b2)(\t2.
          source_call_defeq(source_pureKnot mode fuel)env(SUC d)t1 t2))
        else INR T else INR F` in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_LAMS_INNER] THEN
  MP_TAC(BETA_RULE(ISPECL [cmp;cont;`value:bool`] SOURCE_FUEL_RUNS_BIND)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE] THEN X_GEN_TAC `flag:bool` THEN
    BOOL_CASES_TAC `flag:bool` THEN BOOL_CASES_TAC `source_verifiedChecks mode` THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE;outer SOURCE_FUEL_MONOTONE_BIND];
    DISCH_THEN(fun rule -> REWRITE_TAC[rule]) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `flag:bool` THEN BOOL_CASES_TAC `flag:bool` THEN
    BOOL_CASES_TAC `source_verifiedChecks mode` THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE;
     outer SOURCE_FUEL_RUNS_BIND;GEN `t1:kexpr` (inner SOURCE_FUEL_RUNS_BIND)] THEN MESON_TAC[]])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_LAMS_INNER] THEN
  SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_INFER_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;COND_RAND;COND_RATOR] THEN
  BOOL_CASES_TAC `source_verifiedChecks mode` THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_FUEL_RUNS_PURE])'''),
            # SOURCE_CACHED_LAMS_INNER_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k = X_CHOOSE_THEN x (X_CHOOSE_THEN y k) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun fields ->
    let f = List.nth(CONJUNCTS fields) in
    let expand_bind th = BETA_RULE (GEN_REWRITE_RULE I [SOURCE_CACHED_BIND_RUN] th) in
    let bind = expand_bind (REWRITE_RULE[SOURCE_CACHED_LAMS_INNER] (f 4)) in
    take `ok:bool` `first:source_cached_state` (fun parts ->
      let compare,run = CONJ_PAIR parts in
      let ready,test = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;f 1;f 2;f 3;compare]) in
      let stop flag eqs =
        let answer,state = CONJ_PAIR(REWRITE_RULE(SOURCE_CACHED_PURE_RUN::eqs) run) in
        REWRITE_TAC[state;ready;SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN EXISTS_TAC (rand(concl flag)) THEN
        REWRITE_TAC(answer::SUBS [flag] test::eqs) in
      let proceed flag verify =
        take `t1:kexpr` `second:source_cached_state` (fun one ->
          let inf1,tail = CONJ_PAIR one in
          let good,more = CONJ_PAIR(call SOURCE_CACHED_INFER_RUN_LOCAL [f 0;ready;f 2;inf1]) in
          let frame1,fuel1 = CONJ_PAIR more in
          take `t2:kexpr` `third:source_cached_state` (fun two ->
            let inf2,cmp = CONJ_PAIR two in
            let valid,rest = CONJ_PAIR(call SOURCE_CACHED_INFER_RUN_LOCAL [f 0;good;f 3;inf2]) in
            let frame2,fuel2 = CONJ_PAIR rest in
            let final,result = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;valid;frame1;frame2;cmp]) in
            REWRITE_TAC[final;SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN EXISTS_TAC `T` THEN
            REWRITE_TAC[verify;SUBS [flag] test] THEN MAP_EVERY EXISTS_TAC [`t1:kexpr`;`t2:kexpr`] THEN
            REWRITE_TAC[fuel1;fuel2;result]) (expand_bind tail))
          (expand_bind (REWRITE_RULE[flag;verify] run)) in
      let yes flag = DISJ_CASES_THEN2 (proceed flag) (fun verify -> stop flag [flag;verify])
          (SPEC `source_verifiedChecks mode` BOOL_CASES_AX) in
      DISJ_CASES_THEN2 yes (fun flag -> stop flag [flag]) (SPEC `ok:bool` BOOL_CASES_AX)) bind))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ok first.source_cachedCallDefeq r(SUC d)b1 b2 st=INR(ok,first) /\
    (if ok then if source_verifiedChecks mode then
      source_cachedBind(source_cachedCallInfer r(SUC d)b1)(\t1.
       source_cachedBind(source_cachedCallInfer r(SUC d)b2)(\t2.
        source_cachedCallDefeq r(SUC d)t1 t2))first
     else source_cachedPure T first else source_cachedPure F first)=INR(value,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_LAMS_INNER;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)b1 b2)ok`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN ASM_MESON_TAC[]] THEN
  ASM_CASES_TAC `source_verifiedChecks mode` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?t1 second t2 third.
    source_cachedCallInfer r(SUC d)b1 first=INR(t1,second) /\
    source_cachedCallInfer r(SUC d)b2 second=INR(t2,third) /\
    source_cachedCallDefeq r(SUC d)t1 t2 third=INR(value,next)`
   (X_CHOOSE_THEN `t1:kexpr`(X_CHOOSE_THEN `second:source_cached_state`
    (X_CHOOSE_THEN `t2:kexpr`(X_CHOOSE_THEN `third:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame(SUC d)t1 /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b1)t1`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env third /\ source_frame(SUC d)t2 /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b2)t2`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL])'''),
            # SOURCE_CACHED_LAMS_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let body ih =
    REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
      let f = List.nth(CONJUNCTS inputs) in
      let opened = List.nth(CONJUNCTS(call SOURCE_LAMS_OPENED_FRAMES [f 2;f 3])) in
      let bind = GEN_REWRITE_RULE I [SOURCE_CACHED_BIND_RUN] (REWRITE_RULE[SOURCE_CACHED_LAMS] (f 4)) in
      X_CHOOSE_THEN `ok:bool` (X_CHOOSE_THEN `first:source_cached_state` (fun parts ->
        let cmp,rest = CONJ_PAIR parts in
        let ready,test = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;f 1;opened 0;opened 1;cmp]) in
        let finish eqs facts =
          REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
          REWRITE_TAC([SOURCE_DEFEQ_LAMS;SOURCE_BIND_INR;LET_DEF;LET_END_DEF] @ eqs @ facts) in
        let stop flag eqs run =
          let answer,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_PURE_RUN] run) in
          REWRITE_TAC[state;ready;answer] THEN
          X_CHOOSE_THEN `fuel:num` (fun chosen -> finish eqs [chosen])
            (REWRITE_RULE[SOURCE_FUEL_RUNS] (SUBS [flag] test)) in
        let proceed flag =
          let passed = SUBS [flag] test in
          let run = REWRITE_RULE[flag;SOURCE_CACHED_BIND;SOURCE_CACHED_OPEN_PAIR_RUN;SOURCE_BIND_INR;FST;SND] rest in
          let joint eqs mono result =
            let good,second = CONJ_PAIR result in
            let family th = rand(rator(concl th)) in
            REWRITE_TAC[good] THEN
            MP_TAC(ISPECL [family passed;family second;`T`;`value:bool`] SOURCE_FUEL_RUNS_COMMON) THEN
            REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;mono;passed;second] THEN
            DISCH_THEN(X_CHOOSE_THEN `fuel:num` (fun facts -> finish eqs (CONJUNCTS facts))) in
          let recur th eqs mono actual =
            joint eqs mono (call th [f 0;ready;SUBS eqs (opened 2);SUBS eqs (opened 3);actual]) in
          let plain eqs =
            recur SOURCE_CACHED_LAMS_INNER_SIMULATION eqs SOURCE_KNOT_LAMS_INNER_MONOTONE
              (REWRITE_RULE eqs run) in
          let left = rand(concl(opened 2)) and right = rand(concl(opened 3)) in
          (* Keep the left constructor witnesses fresh during the right split. *)
          let split tm k = STRUCT_CASES_THEN (fun eq -> ASSUME_TAC eq THEN k eq)
            (ISPEC tm (cases "kexpr")) in
          let lam eq = fst(dest_const(fst(strip_comb(rand(concl eq))))) = "ELam" in
          match ih with
            None -> plain []
          | Some step ->
            split left (fun first_eq -> if not(lam first_eq) then plain [first_eq] else
              split right (fun second_eq ->
                let eqs = [first_eq;second_eq] in
                if not(lam second_eq) then plain eqs else
                let same = mk_eq(rand(concl first_eq),rand(concl second_eq)) in
                let close eq = stop flag (eq::eqs) (REWRITE_RULE (eq::eqs) run) in
                let descend neq =
                  joint (neq::eqs) SOURCE_KNOT_LAMS_MONOTONE
                    (call step [f 0;ready;SUBS eqs (opened 2);SUBS eqs (opened 3);
                                REWRITE_RULE (neq::eqs) run]) in
                DISJ_CASES_THEN2 close descend (SPEC same EXCLUDED_MIDDLE))) in
        DISJ_CASES_THEN2 proceed (fun flag -> stop flag [] (REWRITE_RULE[flag] rest))
          (SPEC `ok:bool` BOOL_CASES_AX))) bind) in
  INDUCT_TAC THENL [body None;POP_ASSUM(fun ih -> body (Some ih))])''',
             br'''
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAMS_OPENED_FRAMES];ALL_TAC;
    ASM_MESON_TAC[SOURCE_LAMS_OPENED_FRAMES];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_LAMS;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_OPEN_PAIR_RUN;FST;SND;injectivity "sum";PAIR_EQ]) THEN
  REWRITE_TAC[SOURCE_DEFEQ_LAMS;LET_DEF;LET_END_DEF] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?ok first.source_cachedCallDefeq r d A1 A2 st=INR(ok,first) /\
   source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d A1 A2)ok`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_LAMS_INNER_MONOTONE;SOURCE_KNOT_LAMS_MONOTONE;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_LAMS_INNER_SIMULATION;SOURCE_CACHED_PURE_RUN])'''),
        ],
    ),
    'Source_cached_quick_equality': (
        '9caed75eb07d5a3707bfe22138e3fe6e81eb57b560f81dfba69e35c938cf4d2d',
        [
            # SOURCE_CACHED_PI_QUICK_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k = X_CHOOSE_THEN x (X_CHOOSE_THEN y k) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let a,left = CONJ_PAIR(REWRITE_RULE[SOURCE_FRAME_PI_PARTS] (f 2)) in
    let b,right = CONJ_PAIR(REWRITE_RULE[SOURCE_FRAME_PI_PARTS] (f 3)) in
    let x = MATCH_MP SOURCE_FRAME_OPEN (CONJ b left) in
    let y = MATCH_MP SOURCE_FRAME_OPEN (CONJ b right) in
    let start = GEN_REWRITE_RULE I [SOURCE_CACHED_BIND_RUN] (REWRITE_RULE[SOURCE_CACHED_PI_QUICK] (f 4)) in
    take `ok:bool` `first:source_cached_state` (fun first ->
      let cmp,rest = CONJ_PAIR first in
      let ready,test = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;f 1;a;b;cmp]) in
      let stop flag =
        let answer,state = CONJ_PAIR(REWRITE_RULE[flag;SOURCE_CACHED_PURE_RUN] rest) in
        REWRITE_TAC[answer;state;ready;SOURCE_FUEL_RUNS] THEN
        X_CHOOSE_THEN `fuel:num` (fun chosen ->
          EXISTS_TAC `fuel:num` THEN REWRITE_TAC[chosen;SOURCE_BIND_INR])
            (REWRITE_RULE[SOURCE_FUEL_RUNS] (SUBS [flag] test)) in
      let proceed flag =
        let opened = GEN_REWRITE_RULE LAND_CONV [SOURCE_CACHED_BIND] (REWRITE_RULE[flag] rest) in
        let next = REWRITE_RULE[SOURCE_CACHED_OPEN_PAIR_RUN;SOURCE_BIND_INR;FST;SND;
          SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] opened in
        take `ob:bool` `second:source_cached_state` (fun result ->
          let other,both = CONJ_PAIR result in
          let answer,state = CONJ_PAIR both in
          let good,second = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;ready;x;y;other]) in
          let passed = SUBS [flag] test in
          let family th = rand(rator(concl th)) in
          REWRITE_TAC[answer;state;good;SOURCE_FUEL_RUNS] THEN
          MP_TAC(ISPECL [family passed;family second;`T`;`ob:bool`] SOURCE_FUEL_RUNS_COMMON) THEN
          REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;passed;second] THEN
          DISCH_THEN(X_CHOOSE_THEN `fuel:num` (fun facts ->
            EXISTS_TAC `fuel:num` THEN REWRITE_TAC[SOURCE_BIND_INR;facts]))) next in
      DISJ_CASES_THEN2 proceed stop (SPEC `ok:bool` BOOL_CASES_AX)) start))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `?ok first.source_cachedCallDefeq r d A1 A2 st=INR(ok,first) /\
   (if ok then source_cachedBind(source_cachedCallDefeq r(SUC d)
    (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2))
     (\ob.source_cachedPure(SOME ob))first else source_cachedPure(SOME F)first)=INR(value,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PI_QUICK;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_OPEN_PAIR_RUN;injectivity "sum";PAIR_EQ;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d A1 A2)ok`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `?ob.source_cachedCallDefeq r(SUC d)
     (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2)first=INR(ob,next) /\
     value=SOME ob` (X_CHOOSE_THEN `ob:bool` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_fuelRuns(\fuel.
     source_call_defeq(source_pureKnot mode fuel)env(SUC d)
      (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2))ob`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_call_defeq(source_pureKnot mode fuel)env d A1 A2`;
     `\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)
      (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2)`;
     `T`;`ob:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_FUEL_RUNS] THEN
    MESON_TAC[SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_BIND_INR]])'''),
            # SOURCE_CACHED_QUICK_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let finish eqs head =
      let run = REWRITE_RULE(SOURCE_CACHED_QUICK_DEFEQ::SOURCE_CACHED_BIND_RUN::
        SOURCE_CACHED_PURE_RUN::eqs) (f 4) in
      let close = REWRITE_TAC(SOURCE_QUICK_DEFEQ::eqs) in
      if head = "EForall" then
        close THEN ACCEPT_TAC(call SOURCE_CACHED_PI_QUICK_SIMULATION
          [f 0;f 1;SUBS (List.filter (fun th -> is_eq(concl th)) eqs) (f 2);SUBS (List.filter (fun th -> is_eq(concl th)) eqs) (f 3);run])
      else if head = "ELam" || head = "ESort" then
        X_CHOOSE_THEN `ok:bool` (X_CHOOSE_THEN `first:source_cached_state` (fun parts ->
          let start,rest = CONJ_PAIR parts in
          let answer,state = CONJ_PAIR rest in
          if head = "ESort" then
            let good,result = CONJ_PAIR(call SOURCE_CACHED_COMPARE_LEVEL_SIMULATION [f 1;start]) in
            close THEN REWRITE_TAC[answer;state;good;result;SOURCE_BIND_INR;SOURCE_FUEL_RUNS_PURE]
          else
            let good,result = CONJ_PAIR(call SOURCE_CACHED_LAMS_SIMULATION
              [f 0;f 1;SUBS (List.filter (fun th -> is_eq(concl th)) eqs) (f 2);SUBS (List.filter (fun th -> is_eq(concl th)) eqs) (f 3);start]) in
            close THEN REWRITE_TAC[answer;state;good;SOURCE_FUEL_RUNS] THEN
            X_CHOOSE_THEN `fuel:num` (fun chosen ->
              EXISTS_TAC `fuel:num` THEN REWRITE_TAC[chosen;SOURCE_BIND_INR])
              (REWRITE_RULE[SOURCE_FUEL_RUNS] result))) run
      else
        let answer,state = CONJ_PAIR run in
        close THEN REWRITE_TAC[answer;state;f 1;SOURCE_FUEL_RUNS_PURE] in
    let same eq = finish [eq] "" in
    let different neq =
      (* Keep the left constructor witnesses fresh during the right split. *)
      let split tm k = STRUCT_CASES_THEN (fun eq -> ASSUME_TAC eq THEN k eq)
        (ISPEC tm (cases "kexpr")) in
      let tag th = fst(dest_const(fst(strip_comb(rand(concl th))))) in
      split `a:kexpr` (fun left -> split `b:kexpr` (fun right ->
        let head = if tag left = tag right then tag left else "" in
        let distinct = SUBS [left;right] neq in
        finish [left;right;distinct] head)) in
    DISJ_CASES_THEN2 same different (SPEC `a:kexpr=b` EXCLUDED_MIDDLE)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a:kexpr=b` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_QUICK_DEFEQ;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_QUICK_DEFEQ;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ] THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PI_QUICK_SIMULATION]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_COMPARE_LEVEL_SIMULATION;SOURCE_FUEL_RUNS;
    SOURCE_BIND_INR]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_LAMS_SIMULATION;SOURCE_FUEL_RUNS;
    SOURCE_BIND_INR]) THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS_PURE])'''),
            # SOURCE_CACHED_BOOL_TRUE_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let bind = REWRITE_RULE[SOURCE_CACHED_BOOL_TRUE_SHORTCUT;SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_PURE_RUN] (f 3) in
    X_CHOOSE_THEN `w:kexpr` (X_CHOOSE_THEN `first:source_cached_state` (fun parts ->
      let call,both = CONJ_PAIR parts in
      let answer,state = CONJ_PAIR both in
      let ready,run = CONJ_PAIR(MATCH_MP SOURCE_CACHED_WHNF_RUN_LOCAL
        (end_itlist CONJ [f 0;f 1;f 2;call])) in
      REWRITE_TAC[answer;state;ready;SOURCE_FUEL_RUNS] THEN
      X_CHOOSE_THEN `fuel:num` (fun chosen ->
        EXISTS_TAC `fuel:num` THEN REWRITE_TAC[SOURCE_BOOL_TRUE_SHORTCUT;SOURCE_BIND_INR;chosen])
        (REWRITE_RULE[SOURCE_FUEL_RUNS] (CONJUNCT2 run)))) bind))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_BOOL_TRUE_SHORTCUT;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w.source_cachedCallWhnf r d a st=INR(w,next) /\ value=source_isBoolTrue w`
   (X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)w`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_BOOL_TRUE_SHORTCUT;SOURCE_FUEL_RUNS] THEN
  ASM_MESON_TAC[SOURCE_BIND_INR])'''),
            # SOURCE_CACHED_OFFSET_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let reduce eqs = REWRITE_RULE(SOURCE_CACHED_DEFEQ_OFFSET::SOURCE_CACHED_BIND_RUN::
      SOURCE_CACHED_PURE_RUN::eqs) (f 4) in
    let stop eqs =
      let answer,state = CONJ_PAIR(reduce eqs) in
      REWRITE_TAC(SOURCE_DEFEQ_OFFSET::SOURCE_FUEL_RUNS_PURE::answer::state::f 1::eqs) in
    let both eqs left right =
      let x = MATCH_MP SOURCE_NAT_PRED_FRAME (CONJ (f 2) left) in
      let y = MATCH_MP SOURCE_NAT_PRED_FRAME (CONJ (f 3) right) in
      X_CHOOSE_THEN `ok:bool` (X_CHOOSE_THEN `first:source_cached_state` (fun parts ->
        let call,rest = CONJ_PAIR parts in
        let answer,state = CONJ_PAIR rest in
        let ready,run = CONJ_PAIR(MATCH_MP SOURCE_CACHED_DEFEQ_RUN_LOCAL
          (end_itlist CONJ [f 0;f 1;x;y;call])) in
        REWRITE_TAC[ready;state;answer;SOURCE_FUEL_RUNS] THEN
        X_CHOOSE_THEN `fuel:num` (fun chosen ->
          EXISTS_TAC `fuel:num` THEN REWRITE_TAC(SOURCE_DEFEQ_OFFSET::SOURCE_BIND_INR::chosen::eqs))
          (REWRITE_RULE[SOURCE_FUEL_RUNS] run))) (reduce eqs) in
    let check zero lit =
      let split tm var k = DISJ_CASES_THEN2 (fun eq -> k eq false)
        (X_CHOOSE_THEN var (fun eq -> k eq true)) (ISPEC tm (cases "option")) in
      split `source_natPred a` `x:kexpr` (fun left has_left ->
        split `source_natPred b` `y:kexpr` (fun right has_right ->
          let eqs = [zero;lit;left;right] in
          if has_left && has_right then both eqs left right else stop eqs)) in
    let other zero =
      DISJ_CASES_THEN2 (fun lit -> stop [zero;lit]) (check zero)
        (SPEC `source_isLit a /\ source_isLit b` BOOL_CASES_AX) in
    DISJ_CASES_THEN2 (fun zero -> stop [zero]) other
      (SPEC `source_isNatZero a /\ source_isNatZero b` BOOL_CASES_AX)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_DEFEQ_OFFSET]) THEN REWRITE_TAC[SOURCE_DEFEQ_OFFSET] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  ASM_MESON_TAC[SOURCE_NAT_PRED_FRAME;SOURCE_CACHED_DEFEQ_RUN_LOCAL;
   SOURCE_FUEL_RUNS;SOURCE_BIND_INR;SOURCE_FUEL_RUNS_PURE])'''),
            # SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let stop flag =
      let answer,state = CONJ_PAIR(REWRITE_RULE[flag;SOURCE_CACHED_TRY_UNFOLD_PROJ_APP;
        SOURCE_CACHED_PURE_RUN] (f 3)) in
      REWRITE_TAC[flag;answer;state;f 1;distinctness "option";SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_FUEL_RUNS_PURE] in
    let proceed flag =
      let bind = REWRITE_RULE[flag;SOURCE_CACHED_TRY_UNFOLD_PROJ_APP;SOURCE_CACHED_BIND_RUN;
        SOURCE_CACHED_PURE_RUN] (f 3) in
      X_CHOOSE_THEN `w:kexpr` (X_CHOOSE_THEN `first:source_cached_state` (fun parts ->
        let call,both = CONJ_PAIR parts in
        let answer,state = CONJ_PAIR both in
        let ready,run = CONJ_PAIR(MATCH_MP SOURCE_CACHED_CORE_RUN_LOCAL
          (end_itlist CONJ [f 0;f 1;f 2;call])) in
        let frame,fuel = CONJ_PAIR run in
        REWRITE_TAC[answer;state;ready;SOURCE_FUEL_RUNS] THEN CONJ_TAC THENL
         [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[distinctness "option";injectivity "option"] THEN
          MP_TAC frame THEN MESON_TAC[];
          X_CHOOSE_THEN `fuel:num` (fun chosen ->
            EXISTS_TAC `fuel:num` THEN REWRITE_TAC[flag;SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_BIND_INR;chosen])
            (REWRITE_RULE[SOURCE_FUEL_RUNS] fuel)])) bind in
    DISJ_CASES_THEN2 proceed stop (SPEC `source_headIsProj e` BOOL_CASES_AX)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_headIsProj e` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_TRY_UNFOLD_PROJ_APP;
     SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_FUEL_RUNS_PURE;distinctness "option"] THEN
    ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?out.source_cachedCallWhnfCore r F d e st=INR(out,next) /\
   value=(if out=e then NONE else SOME out)` (X_CHOOSE_THEN `out:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_TRY_UNFOLD_PROJ_APP;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d out /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e)out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_FUEL_RUNS] THEN
  ASM_MESON_TAC[SOURCE_BIND_INR;distinctness "option";injectivity "option"])'''),
        ],
    ),
    'Source_cached_delta_step': (
        'b36c62aa34f475aa37fea22b27a5bc189132504cb6de0b712e6fc829b3ad1231',
        [
            # SOURCE_CACHED_DELTA_QUICK_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let run = REWRITE_RULE[SOURCE_CACHED_DELTA_QUICK;SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_PURE_RUN](f 4) in
    X_CHOOSE_THEN `q:bool option` (X_CHOOSE_THEN `first:source_cached_state` (fun step ->
      let quick,res = CONJ_PAIR step in
      let ok,runs = CONJ_PAIR(MATCH_MP SOURCE_CACHED_QUICK_SIMULATION
        (end_itlist CONJ [f 0;f 1;f 2;f 3;quick])) in
      REWRITE_TAC[res;ok] THEN CONJ_TAC THENL
       [DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `bq:bool` SUBST1_TAC)
         (ISPEC `q:bool option` (cases "option")) THENL
          [ALL_TAC;BOOL_CASES_TAC `bq:bool`] THEN
        REWRITE_TAC[distinctness "source_delta_step";injectivity "source_delta_step"] THEN
        MESON_TAC[f 2;f 3];
        REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_DELTA_QUICK] THEN
        X_CHOOSE_THEN `n:num` (fun success ->
          EXISTS_TAC `n:num` THEN REWRITE_TAC[success;SOURCE_BIND_INR])
         (REWRITE_RULE[SOURCE_FUEL_RUNS] runs)])) run))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DELTA_QUICK;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q.source_cachedQuickDefeq mode r d a b st=INR(q,next) /\
   value=(match q with SOME T->SourceDeltaEq | SOME F->SourceDeltaDiff | NONE->SourceDeltaCont a b)`
   (X_CHOOSE_THEN `q:bool option` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_quickDefEq mode(source_pureKnot mode fuel)env d a b)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_QUICK_SIMULATION];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `ok:bool` SUBST_ALL_TAC)
   (ISPEC `q:bool option`(cases "option")) THENL [ALL_TAC;BOOL_CASES_TAC `ok:bool`] THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_QUICK;
   SOURCE_FUEL_RUNS;distinctness "source_delta_step";injectivity "source_delta_step"] THEN
  ASM_MESON_TAC[SOURCE_BIND_INR])'''),
            # SOURCE_CACHED_DELTA_LEFT_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  (* Normalize the instantiated fuel families before extracting their
     shared witness so the resulting equalities rewrite the pure calls. *)
  let core_mono = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoCore T` SOURCE_KNOT_UNARY_FAMILY_MONOTONE) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let run = REWRITE_RULE[SOURCE_CACHED_DELTA_LEFT;SOURCE_CACHED_BIND_RUN](f 6) in
    X_CHOOSE_THEN `out:kexpr option` (X_CHOOSE_THEN `first:source_cached_state` (fun step ->
      let read,rest = CONJ_PAIR step in
      let ok,found = CONJ_PAIR(call SOURCE_CACHED_UNFOLD_RUN [f 3;f 1;read]) in
      DISJ_CASES_THEN2
       (fun miss -> REWRITE_TAC[TRANS found miss;REWRITE_RULE[miss;SOURCE_CACHED_PURE_RUN]rest;
         ok;SOURCE_DELTA_LEFT;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"])
       (X_CHOOSE_THEN `a2:kexpr` (fun hit ->
         let unfolded = TRANS found hit in
         let frame = call SOURCE_DELTA_OUTPUT_FRAME [f 0;f 4;unfolded] in
         X_CHOOSE_THEN `a3:kexpr` (X_CHOOSE_THEN `second:source_cached_state` (fun body ->
           let core,quick = CONJ_PAIR body in
           let ok2,more = CONJ_PAIR(call SOURCE_CACHED_CORE_RUN_LOCAL [f 2;ok;frame;core]) in
           let frame2,runs = CONJ_PAIR more in
           let ok3,post = CONJ_PAIR(call SOURCE_CACHED_DELTA_QUICK_SIMULATION
             [f 2;ok2;frame2;f 5;quick]) in
           let valid,finish = CONJ_PAIR post in
           CONJ_TAC THENL [ACCEPT_TAC ok3;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
           MP_TAC(BETA_RULE(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2`;
             `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b`;
             `a3:kexpr`;`value:source_delta_step`] SOURCE_FUEL_RUNS_COMMON)) THEN
           ANTS_TAC THENL
            [REWRITE_TAC[core_mono;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;runs;finish];
             DISCH_THEN(X_CHOOSE_THEN `n:num` (fun success ->
               REWRITE_TAC[SOURCE_DELTA_LEFT;unfolded;SOURCE_FUEL_RUNS] THEN
               EXISTS_TAC `n:num` THEN REWRITE_TAC[success;SOURCE_BIND_INR]))]))
          (REWRITE_RULE[hit;SOURCE_CACHED_BIND_RUN]rest)))
       (ISPEC `out:kexpr option` (cases "option")))) run) THEN
  (fun (_,w) -> failwith ("unresolved delta_left goal " ^ string_of_term w)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?out first.source_cachedUnfoldDefinition fe a st=INR(out,first) /\
   (match out with SOME a2->source_cachedBind(source_cachedCallWhnfCore r T d a2)
    (\a3.source_cachedDeltaQuick mode r d a3 b)first | NONE->source_cachedPure SourceDeltaUnknown first)=INR(value,next)`
   (X_CHOOSE_THEN `out:kexpr option`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DELTA_LEFT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_unfoldDefinition env a=out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)
   (ISPEC `out:kexpr option`(cases "option")) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DELTA_LEFT;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d a2` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `?a3 second.source_cachedCallWhnfCore r T d a2 first=INR(a3,second) /\
   source_cachedDeltaQuick mode r d a3 b second=INR(value,next)`
   (X_CHOOSE_THEN `a3:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d a3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2)a3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DELTA_QUICK_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2`;
   `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b`;
   `a3:kexpr`;`value:source_delta_step`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_DELTA_LEFT;SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]])'''),
            # SOURCE_CACHED_DELTA_RIGHT_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let core_mono = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoCore T` SOURCE_KNOT_UNARY_FAMILY_MONOTONE) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let run = REWRITE_RULE[SOURCE_CACHED_DELTA_RIGHT;SOURCE_CACHED_BIND_RUN](f 6) in
    X_CHOOSE_THEN `out:kexpr option` (X_CHOOSE_THEN `first:source_cached_state` (fun step ->
      let read,rest = CONJ_PAIR step in
      let ok,found = CONJ_PAIR(call SOURCE_CACHED_UNFOLD_RUN [f 3;f 1;read]) in
      DISJ_CASES_THEN2
       (fun miss -> REWRITE_TAC[TRANS found miss;REWRITE_RULE[miss;SOURCE_CACHED_PURE_RUN]rest;
         ok;SOURCE_DELTA_RIGHT;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"])
       (X_CHOOSE_THEN `b2:kexpr` (fun hit ->
         let unfolded = TRANS found hit in
         let frame = call SOURCE_DELTA_OUTPUT_FRAME [f 0;f 5;unfolded] in
         X_CHOOSE_THEN `b3:kexpr` (X_CHOOSE_THEN `second:source_cached_state` (fun body ->
           let core,quick = CONJ_PAIR body in
           let ok2,more = CONJ_PAIR(call SOURCE_CACHED_CORE_RUN_LOCAL [f 2;ok;frame;core]) in
           let frame2,runs = CONJ_PAIR more in
           let ok3,post = CONJ_PAIR(call SOURCE_CACHED_DELTA_QUICK_SIMULATION
             [f 2;ok2;f 4;frame2;quick]) in
           let valid,finish = CONJ_PAIR post in
           CONJ_TAC THENL [ACCEPT_TAC ok3;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
           MP_TAC(BETA_RULE(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2`;
             `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b3`;
             `b3:kexpr`;`value:source_delta_step`] SOURCE_FUEL_RUNS_COMMON)) THEN
           ANTS_TAC THENL
            [REWRITE_TAC[core_mono;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;runs;finish];
             DISCH_THEN(X_CHOOSE_THEN `n:num` (fun success ->
               REWRITE_TAC[SOURCE_DELTA_RIGHT;unfolded;SOURCE_FUEL_RUNS] THEN
               EXISTS_TAC `n:num` THEN REWRITE_TAC[success;SOURCE_BIND_INR]))]))
          (REWRITE_RULE[hit;SOURCE_CACHED_BIND_RUN]rest)))
       (ISPEC `out:kexpr option` (cases "option")))) run) THEN
  (fun (_,w) -> failwith ("unresolved delta_right goal " ^ string_of_term w)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?out first.source_cachedUnfoldDefinition fe b st=INR(out,first) /\
   (match out with SOME b2->source_cachedBind(source_cachedCallWhnfCore r T d b2)
    (\b3.source_cachedDeltaQuick mode r d a b3)first | NONE->source_cachedPure SourceDeltaUnknown first)=INR(value,next)`
   (X_CHOOSE_THEN `out:kexpr option`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DELTA_RIGHT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_unfoldDefinition env b=out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)
   (ISPEC `out:kexpr option`(cases "option")) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DELTA_RIGHT;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d b2` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `?b3 second.source_cachedCallWhnfCore r T d b2 first=INR(b3,second) /\
   source_cachedDeltaQuick mode r d a b3 second=INR(value,next)`
   (X_CHOOSE_THEN `b3:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d b3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2)b3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b3)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DELTA_QUICK_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2`;
   `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b3`;
   `b3:kexpr`;`value:source_delta_step`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_DELTA_RIGHT;SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]])'''),
            # SOURCE_CACHED_DELTA_BOTH_TRACE
            (br'''
  (* Peel both reads in order before inspecting either result. The option
     split is then local to the continuation, with no search for states. *)
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_DELTA_BOTH;SOURCE_CACHED_BIND_RUN;RIGHT_EXISTS_AND_THM] THEN
  REPLICATE_TAC 2 (REPLICATE_TAC 2 (AP_TERM_TAC THEN ABS_TAC) THEN AP_TERM_TAC) THEN
  REPLICATE_TAC 2 (source_refinement_match_case_tac THEN
   REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;RIGHT_EXISTS_AND_THM;
    injectivity "option";distinctness "option";UNWIND_THM1;UNWIND_THM2]))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DELTA_BOTH;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[cases "option";injectivity "option";distinctness "option"])'''),
            # SOURCE_CACHED_DELTA_BOTH_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k = X_CHOOSE_THEN x (X_CHOOSE_THEN y k) in
  let core_mono = REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoCore T` SOURCE_KNOT_UNARY_FAMILY_MONOTONE) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let run = REWRITE_RULE[SOURCE_CACHED_DELTA_BOTH_TRACE](f 6) in
    take `la:kexpr option` `first:source_cached_state`
     (take `rb:kexpr option` `second:source_cached_state` (fun trace ->
       let read1,rest = CONJ_PAIR trace in
       let read2,branches = CONJ_PAIR rest in
       let ok1,ua = CONJ_PAIR(call SOURCE_CACHED_UNFOLD_RUN [f 3;f 1;read1]) in
       let ok2,ub = CONJ_PAIR(call SOURCE_CACHED_UNFOLD_RUN [ok1;f 1;read2]) in
       let stuck miss =
         let failed,res = CONJ_PAIR miss in
         let close other none =
           REWRITE_TAC[SOURCE_DELTA_BOTH;ua;ub;none;res;ok2;SOURCE_FUEL_RUNS_PURE;
            distinctness "source_delta_step"] THEN
           STRUCT_CASES_TAC(ISPEC other (cases "option")) THEN REWRITE_TAC[SOURCE_FUEL_RUNS_PURE] in
         DISJ_CASES_THEN2 (close `rb:kexpr option`) (close `la:kexpr option`) failed in
       let advance body =
         let g = List.nth(CONJUNCTS body) in
         let ha = TRANS ua (g 0) and hb = TRANS ub (g 1) in
         let fa = call SOURCE_DELTA_OUTPUT_FRAME [f 0;f 4;ha] in
         let fb = call SOURCE_DELTA_OUTPUT_FRAME [f 0;f 5;hb] in
         let ok3,morea = CONJ_PAIR(call SOURCE_CACHED_CORE_RUN_LOCAL [f 2;ok2;fa;g 2]) in
         let ok4,moreb = CONJ_PAIR(call SOURCE_CACHED_CORE_RUN_LOCAL [f 2;ok3;fb;g 3]) in
         let framea,runsa = CONJ_PAIR morea and frameb,runsb = CONJ_PAIR moreb in
         let ok5,post = CONJ_PAIR(call SOURCE_CACHED_DELTA_QUICK_SIMULATION
           [f 2;ok4;framea;frameb;g 4]) in
         let valid,finish = CONJ_PAIR post in
         CONJ_TAC THENL [ACCEPT_TAC ok5;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
         MP_TAC(BETA_RULE(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2`;
           `\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2`;
           `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b3`;
           `a3:kexpr`;`b3:kexpr`;`value:source_delta_step`] SOURCE_FUEL_RUNS_THREE)) THEN
         ANTS_TAC THENL
          [REWRITE_TAC[core_mono;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;runsa;runsb;finish];
           DISCH_THEN(X_CHOOSE_THEN `n:num` (fun success ->
             REWRITE_TAC[SOURCE_DELTA_BOTH;ha;hb;SOURCE_FUEL_RUNS] THEN
             EXISTS_TAC `n:num` THEN REWRITE_TAC[success;SOURCE_BIND_INR]))] in
       DISJ_CASES_THEN2 stuck
        (take `a2:kexpr` `b2:kexpr`
          (take `a3:kexpr` `third:source_cached_state`
            (take `b3:kexpr` `fourth:source_cached_state` advance))) branches)) run) THEN
  (fun (_,w) -> failwith ("unresolved delta_both goal " ^ string_of_term w)))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DELTA_BOTH_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_unfoldDefinition env a=left`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_unfoldDefinition env b=right`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `a2:kexpr`(X_CHOOSE_THEN `b2:kexpr`(X_CHOOSE_THEN `a3:kexpr`
    (X_CHOOSE_THEN `third:source_cached_state`(X_CHOOSE_THEN `b3:kexpr`
     (X_CHOOSE_THEN `fourth:source_cached_state` STRIP_ASSUME_TAC))))))) THENL
   [ASM_REWRITE_TAC[SOURCE_DELTA_BOTH;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"] THEN
    ASM_MESON_TAC[cases "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d a2 /\ source_frame d b2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env third /\ source_frame d a3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2)a3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env fourth /\ source_frame d b3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2)b3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b3)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DELTA_QUICK_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2`;
   `\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2`;
   `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b3`;
   `a3:kexpr`;`b3:kexpr`;`value:source_delta_step`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_DELTA_BOTH;SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]])'''),
            # SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take v k = X_CHOOSE_THEN v (X_CHOOSE_THEN `mid:source_cached_state` k) in
  let family th =
    let head,v = dest_comb(concl th) in rand head,v in
  let join first sim =
    let ok,more = CONJ_PAIR sim in
    let valid,run = CONJ_PAIR more in
    let p,x = family first and q,y = family run in
    CONJ_TAC THENL [ACCEPT_TAC ok;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
    MP_TAC(BETA_RULE(ISPECL [p;q;x;y] SOURCE_FUEL_RUNS_COMMON)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[first;run;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
      REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
      MESON_TAC[SOURCE_UNFOLD_PROJ_APP_REFINES;SOURCE_DEFEQ_SPINE_REFINES;
       SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES];
      DISCH_THEN(X_CHOOSE_THEN `n:num` (fun success ->
        REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `n:num` THEN
        REWRITE_TAC[success;SOURCE_BIND_INR]))] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let guards = MATCH_MP SOURCE_INDEXED_DELTA_GUARDS (f 1) in
    let step th ok trace = call th [f 0;f 1;f 2;ok;f 4;f 5;trace] in
    let direct th = DISCH_THEN(fun trace -> ACCEPT_TAC(step th (f 3) trace)) in
    let project from_b fallback =
      REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN
      DISCH_THEN(take `proj:kexpr option` (fun trace ->
        let read,rest = CONJ_PAIR trace in
        let ok,more = CONJ_PAIR(call SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION
          [f 2;f 3;(if from_b then f 5 else f 4);read]) in
        let frames,runs = CONJ_PAIR more in
        DISJ_CASES_THEN2
         (fun miss ->
           join (SUBS[miss]runs) (step fallback ok (REWRITE_RULE[miss]rest)))
         (X_CHOOSE_THEN `pout:kexpr` (fun hit ->
           let frame = MATCH_MP frames hit in
           let fa,fb = if from_b then f 4,frame else frame,f 5 in
           join (SUBS[hit]runs) (call SOURCE_CACHED_DELTA_QUICK_SIMULATION
             [f 2;ok;fa;fb;REWRITE_RULE[hit]rest])))
         (ISPEC `proj:kexpr option` (cases "option")))) in
    let both = step SOURCE_CACHED_DELTA_BOTH_SIMULATION in
    let spine =
      REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN
      DISCH_THEN(take `same:bool` (fun trace ->
        let read,rest = CONJ_PAIR trace in
        let ok,runs = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_SPINE_SIMULATION
          [f 2;f 3;f 4;f 5;read]) in
        DISJ_CASES_THEN2
         (fun yes ->
           let res = REWRITE_RULE[yes;SOURCE_CACHED_PURE_RUN]rest in
           REWRITE_TAC[res;ok;distinctness "source_delta_step";SOURCE_FUEL_RUNS] THEN
           X_CHOOSE_THEN `n:num` (fun success ->
             EXISTS_TAC `n:num` THEN REWRITE_TAC[success;SOURCE_BIND_INR])
            (REWRITE_RULE[SOURCE_FUEL_RUNS;yes]runs))
         (fun no -> join (SUBS[no]runs) (both ok (REWRITE_RULE[no]rest)))
         (SPEC `same:bool` BOOL_CASES_AX))) in
    let skip =
      REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_BIND_INR] THEN
      DISCH_THEN(take `same:bool` (fun trace ->
        let read,rest = CONJ_PAIR trace in
        let skip = REWRITE_RULE[SOURCE_CACHED_PURE_RUN]read in
        ACCEPT_TAC(both (f 3) (REWRITE_RULE[skip]rest)))) in
    MP_TAC(f 6) THEN REWRITE_TAC[guards;SOURCE_CACHED_LAZY_DELTA_STEP;SOURCE_LAZY_DELTA_STEP;
      LET_DEF;LET_END_DEF] THEN
    BOOL_CASES_TAC `source_unfoldableHead env a` THEN REWRITE_TAC[] THEN
    BOOL_CASES_TAC `source_unfoldableHead env b` THEN REWRITE_TAC[] THENL
     [BOOL_CASES_TAC `source_hintLt (source_headHint env b) (source_headHint env a)` THEN
      REWRITE_TAC[] THENL [direct SOURCE_CACHED_DELTA_LEFT_SIMULATION;ALL_TAC] THEN
      BOOL_CASES_TAC `source_hintLt (source_headHint env a) (source_headHint env b)` THEN
      REWRITE_TAC[] THENL [direct SOURCE_CACHED_DELTA_RIGHT_SIMULATION;ALL_TAC] THEN
      BOOL_CASES_TAC `source_sameRegular (source_headHint env a) (source_headHint env b) /\
        source_sameConstHeads a b` THEN REWRITE_TAC[] THENL [spine;skip];
      project true SOURCE_CACHED_DELTA_LEFT_SIMULATION;
      project false SOURCE_CACHED_DELTA_RIGHT_SIMULATION;
      REWRITE_TAC[SOURCE_CACHED_PURE_RUN] THEN DISCH_THEN(fun res ->
        REWRITE_TAC[res;f 3;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"])]) THEN
  (fun (_,w) -> failwith ("unresolved lazy_delta_step goal " ^ string_of_term w)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!e.source_indexedUnfoldableHead fe e <=> source_unfoldableHead env e) /\
   (!e.source_indexedHeadHint fe e=source_headHint env e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_DELTA_GUARDS];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF]) THEN
  ASM_REWRITE_TAC[SOURCE_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT STRIP_TAC THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_DELTA_LEFT_SIMULATION;SOURCE_CACHED_DELTA_RIGHT_SIMULATION;
   SOURCE_CACHED_DELTA_BOTH_SIMULATION;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"]) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
   SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION;SOURCE_CACHED_DEFEQ_SPINE_SIMULATION;
   SOURCE_CACHED_DELTA_QUICK_SIMULATION;SOURCE_CACHED_DELTA_BOTH_SIMULATION;
   SOURCE_CACHED_DELTA_LEFT_SIMULATION;SOURCE_CACHED_DELTA_RIGHT_SIMULATION;
   SOURCE_FUEL_RUNS_COMMON;SOURCE_UNFOLD_PROJ_APP_REFINES;SOURCE_DEFEQ_SPINE_REFINES;
   SOURCE_FUEL_MONOTONE;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES])'''),
        ],
    ),
    'Source_cached_delta_loops': (
        '0979ad256546847c7239e11338ed00ffdaa7fb5369d4ae914bd59a5579461102',
        [
            # SOURCE_CACHED_LAZY_DELTA_TRACE
            (br'''
  (* Expose each result under its two bind witnesses. Only a successful
     native comparison subsequently drops an intermediate state. *)
  let reduce = REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;
    RIGHT_EXISTS_AND_THM;GSYM CONJ_ASSOC;UNWIND_THM1;UNWIND_THM2;
    injectivity "option";distinctness "option";injectivity "source_delta_step";
    distinctness "source_delta_step"] in
  let peel =
    REPLICATE_TAC 2 (AP_TERM_TAC THEN ABS_TAC) THEN AP_TERM_TAC THEN
    source_refinement_match_case_tac THEN reduce in
  (* Apply the forward and backward implications separately to each
     native-result branch left by peel. *)
  let compare = AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CHOOSE_THEN (fun trace ->
      let read,rest = CONJ_PAIR trace in
      let verdict,state = CONJ_PAIR rest in
      REWRITE_TAC[state;verdict;read]));
    DISCH_THEN(fun trace ->
      EXISTS_TAC `next:source_cached_state` THEN REWRITE_TAC[trace])] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION] THEN reduce THEN
  REPEAT peel THEN compare)''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  MESON_TAC[cases "option";cases "source_delta_step";
   injectivity "option";distinctness "option";injectivity "source_delta_step";
   distinctness "source_delta_step"])'''),
            # SOURCE_CACHED_LAZY_DELTA_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k = X_CHOOSE_THEN x (X_CHOOSE_THEN y k) in
  (* Give every successful call the sum of the witnessed fuels. All bounds
     are derived by addition and transitivity, including the recursive call. *)
  let rec bounds = function
    | [] -> failwith "empty fuel trace"
    | [f] -> f,[SPEC f LE_REFL]
    | f::fs ->
      let total,le = bounds fs in
      let left = SPECL [f;total] LE_ADD and right = SPECL [f;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV
      [SOURCE_KNOT_LAZY_LOOPS_MONOTONE;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
       SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect fs calls = function
    | [] ->
      let total,le = bounds fs in
      EXISTS_TAC total THEN REWRITE_TAC (SOURCE_BIND_INR::map2 lift calls le)
    | run::runs ->
      let fuel = genvar `:num` in
      X_CHOOSE_THEN fuel (fun ev -> collect (fuel::fs) ((run,ev)::calls) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS]run) in
  let fuel rules runs =
    REWRITE_TAC(SOURCE_FUEL_RUNS::SOURCE_LAZY_DELTA_REDUCTION::rules) THEN collect [] [] runs in
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let verdict rules runs ok res =
      REWRITE_TAC[ok;res;distinctness "source_lazy_result"] THEN fuel rules runs in
    let delta rules runs ok trace =
      let step,branches = CONJ_PAIR trace in
      let post,more = CONJ_PAIR(call SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION
        [f 0;f 1;f 2;ok;f 4;f 5;step]) in
      let frames,progress = CONJ_PAIR more in
      let follow choice = (SUBS[choice]progress)::runs in
      let again branch =
        let cont,recur = CONJ_PAIR branch in
        let fa,fb = CONJ_PAIR(MATCH_MP frames cont) in
        let final,extra = CONJ_PAIR(call ih [f 0;f 1;f 2;post;fa;fb;recur]) in
        let valid,finish = CONJ_PAIR extra in
        CONJ_TAC THENL [ACCEPT_TAC final;CONJ_TAC THENL [ACCEPT_TAC valid;ALL_TAC]] THEN
        fuel rules (finish::follow cont) in
      let stop branch =
        let choice,res = CONJ_PAIR branch in
        REWRITE_TAC[post;res;distinctness "source_lazy_result";injectivity "source_lazy_result"] THEN
        TRY(CONJ_TAC THENL [MESON_TAC[f 4;f 5];ALL_TAC]) THEN fuel rules (follow choice) in
      DISJ_CASES_THEN2 (take `a2:kexpr` `b2:kexpr` again)
        (DISJ_CASES_THEN2 stop (DISJ_CASES_THEN stop)) branches in
    let native left ok runs enabled trace after =
      let read,branches = CONJ_PAIR trace in
      let fr = if left then f 4 else f 5 in
      let use = REWRITE_RULE[enabled]read in
      let args h = [f 2;ok;f 1;fr;h] in
      let post,success = CONJ_PAIR(call SOURCE_CACHED_REDUCE_NAT_SIMULATION (args use)) in
      let hit evidence =
        let some,rest = CONJ_PAIR evidence in
        let cmp,res = CONJ_PAIR rest in
        let frame = CONJUNCT2(call SOURCE_CACHED_NATIVE_OUTPUT_FRAME (args(SUBS[some]use))) in
        let fa,fb = if left then frame,f 5 else f 4,frame in
        let final,compared = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 2;post;fa;fb;cmp]) in
        verdict [enabled] (compared::SUBS[some]success::runs) final res in
      let miss evidence =
        let none,rest = CONJ_PAIR evidence in
        after post (SUBS[none]success::runs) rest in
      DISJ_CASES_THEN2 (take `out:kexpr` `v:bool` hit) miss branches in
    let skip disabled trace after =
      let read,branches = CONJ_PAIR trace in
      let pure = REWRITE_RULE[disabled;SOURCE_CACHED_PURE_RUN]read in
      after (REWRITE_RULE[pure;distinctness "option"]branches) in
    let expect = take `q:source_delta_step` `fourth:source_cached_state` in
    let first_nat = take `an:kexpr option` `second:source_cached_state` in
    let second_nat = take `bn:kexpr option` `third:source_cached_state` in
    let start trace =
      let offset,branches = CONJ_PAIR trace in
      let ok,offrun = CONJ_PAIR(call SOURCE_CACHED_OFFSET_SIMULATION
        [f 2;f 3;f 4;f 5;offset]) in
      let done_now got =
        let some,res = CONJ_PAIR got in
        verdict [] [SUBS[some]offrun] ok res in
      let more got =
        let none,left = CONJ_PAIR got in
        let runs = [SUBS[none]offrun] in
        DISJ_CASES_THEN2
         (fun yes -> first_nat (fun l -> native true ok runs yes l
           (fun ok2 runs2 -> second_nat (fun r -> native false ok2 runs2 yes r
             (fun ok3 runs3 -> expect (delta [yes] runs3 ok3))))) left)
         (fun no -> first_nat (fun l -> skip no l
           (second_nat (fun r -> skip no r (expect (delta [no] runs ok))))) left)
         (SPEC `source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)`
           BOOL_CASES_AX) in
      DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:bool` done_now) more branches in
    take `off:bool option` `first:source_cached_state` start
      (REWRITE_RULE[SOURCE_CACHED_LAZY_DELTA_TRACE](f 6)))))''',
             br'''
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`n:num`;`mode:source_mode`;`r:source_cached_calls`;`fe:source_indexed_env`;
   `d:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:source_lazy_result`;`next:source_cached_state`]
   SOURCE_CACHED_LAZY_DELTA_TRACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `off:bool option`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_defeqOffset(source_pureKnot mode fuel)env d a b)off`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_OFFSET_SIMULATION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
    ASM_MESON_TAC[SOURCE_BIND_INR;distinctness "source_lazy_result"];ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)` THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM DISJ_CASES_TAC) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_NATIVE_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_REDUCE_NAT_SIMULATION;SOURCE_CACHED_NATIVE_OUTPUT_FRAME;
   SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION;
   SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_NATIVE_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;distinctness "source_lazy_result";
   injectivity "source_lazy_result"])'''),
            # SOURCE_CACHED_LAZY_PROJ_TRACE
            (br'''
  let reduce = REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;
    RIGHT_EXISTS_AND_THM;GSYM CONJ_ASSOC;UNWIND_THM1;UNWIND_THM2;
    injectivity "option";distinctness "option";injectivity "source_delta_step";
    distinctness "source_delta_step"] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION] THEN reduce THEN
  REPLICATE_TAC 3
   (REPLICATE_TAC 2 (AP_TERM_TAC THEN ABS_TAC) THEN AP_TERM_TAC THEN
    source_refinement_match_case_tac THEN reduce))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  MESON_TAC[cases "option";cases "source_delta_step";
   injectivity "option";distinctness "option";injectivity "source_delta_step";
   distinctness "source_delta_step"])'''),
            # SOURCE_CACHED_LAZY_PROJ_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k = X_CHOOSE_THEN x (X_CHOOSE_THEN y k) in
  (* Give every successful call the sum of the witnessed fuels. All bounds
     are derived by addition and transitivity, including the recursive call. *)
  let rec bounds = function
    | [] -> failwith "empty fuel trace"
    | [f] -> f,[SPEC f LE_REFL]
    | f::fs ->
      let total,le = bounds fs in
      let left = SPECL [f;total] LE_ADD and right = SPECL [f;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV
      [SOURCE_KNOT_LAZY_LOOPS_MONOTONE;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
       SOURCE_KNOT_BINARY_FAMILY_MONOTONE] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect fs calls = function
    | [] ->
      let total,le = bounds fs in
      EXISTS_TAC total THEN REWRITE_TAC (SOURCE_BIND_INR::map2 lift calls le)
    | run::runs ->
      let fuel = genvar `:num` in
      X_CHOOSE_THEN fuel (fun ev -> collect (fuel::fs) ((run,ev)::calls) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS]run) in
  let fuel runs =
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_LAZY_DELTA_PROJ_REDUCTION] THEN collect [] [] runs in
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let close runs sim =
      let final,finish = CONJ_PAIR sim in
      CONJ_TAC THENL [ACCEPT_TAC final;fuel (finish::runs)] in
    let compare runs ok fa fb cmp =
      close runs (call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 3;ok;fa;fb;cmp]) in
    let reduce runs ok frame trace on_some =
      let read,branches = CONJ_PAIR trace in
      let args h = [f 3;ok;f 1;f 2;frame;h] in
      let post,rest = CONJ_PAIR(call SOURCE_CACHED_PROJECTION_SIMULATION (args read)) in
      let progress = CONJUNCT2 rest in
      let miss got =
        let none,cmp = CONJ_PAIR got in
        compare (SUBS[none]progress::runs) post (f 5) (f 6) cmp in
      let hit got =
        let some,cont = CONJ_PAIR got in
        let valid = CONJUNCT2(call SOURCE_CACHED_PROJECTION_OUTPUT_FRAME (args(SUBS[some]read))) in
        on_some (SUBS[some]progress::runs) post valid cont in
      DISJ_CASES_THEN2 miss (X_CHOOSE_THEN (genvar `:kexpr`) hit) branches in
    let start trace =
      let step,branches = CONJ_PAIR trace in
      let ok,more = CONJ_PAIR(call SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION
        [f 0;f 1;f 3;f 4;f 5;f 6;step]) in
      let frames,progress = CONJ_PAIR more in
      let again branch =
        let cont,recur = CONJ_PAIR branch in
        let fa,fb = CONJ_PAIR(MATCH_MP frames cont) in
        close [SUBS[cont]progress] (call ih [f 0;f 1;f 2;f 3;ok;fa;fb;recur]) in
      let equal branch =
        let same,res = CONJ_PAIR branch in
        REWRITE_TAC[ok;res] THEN fuel [SUBS[same]progress] in
      let other branch =
        let choices,rest = CONJ_PAIR branch in
        let proceed choice =
          take `la:kexpr option` `second:source_cached_state` (fun left ->
            reduce [SUBS[choice]progress] ok (f 5) left
              (fun runs2 ok2 fa -> take `rb:kexpr option` `third:source_cached_state`
                (fun right -> reduce runs2 ok2 (f 6) right
                  (fun runs3 ok3 fb -> compare runs3 ok3 fa fb)))) rest in
        DISJ_CASES_THEN proceed choices in
      DISJ_CASES_THEN2 (take `a2:kexpr` `b2:kexpr` again)
        (DISJ_CASES_THEN2 equal other) branches in
    take `q:source_delta_step` `first:source_cached_state` start
      (REWRITE_RULE[SOURCE_CACHED_LAZY_PROJ_TRACE;RIGHT_EXISTS_AND_THM](f 7)))))''',
             br'''
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`n:num`;`mode:source_mode`;`r:source_cached_calls`;`fe:source_indexed_env`;
   `d:num`;`sn:kname`;`i:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:bool`;
   `next:source_cached_state`]SOURCE_CACHED_LAZY_PROJ_TRACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:source_delta_step`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   (!x y.q=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_lazyDeltaStep mode(source_pureKnot mode fuel)env d a b)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LAZY_DELTA_PROJ_REDUCTION] THEN
  REPEAT(FIRST_X_ASSUM DISJ_CASES_TAC) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_SIMULATION;SOURCE_CACHED_PROJECTION_OUTPUT_FRAME;
   SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_LAZY_LOOPS_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DELTA_FAMILIES_MONOTONE])'''),
            # SOURCE_CACHED_PROJ_PAIR_SIMULATION
            (br'''
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_DEFEQ_PROJ_PAIR;SOURCE_DEFEQ_PROJ_PAIR] THEN
  REPEAT(source_refinement_match_case_tac THEN REWRITE_TAC[]) THEN
  TRY(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE;SOURCE_FRAME_PROJ] THEN
  DISCH_THEN(fun inputs ->
    try ACCEPT_TAC(MATCH_MP SOURCE_CACHED_LAZY_PROJ_SIMULATION inputs)
    with Failure _ -> REWRITE_TAC[inputs]))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_DEFEQ_PROJ_PAIR]) THEN
  REWRITE_TAC[SOURCE_DEFEQ_PROJ_PAIR] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[] THEN
   RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN])) THEN
  ASM_MESON_TAC[SOURCE_CACHED_LAZY_PROJ_SIMULATION;SOURCE_FRAME_PROJ;
   SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE])'''),
        ],
    ),
    'Source_cached_eta_equality': (
        '7024d59c7f0ad3c96cbd677f7e3c0ee4abdb845da8ae548ccfedd8de5ffff690',
        [
            # SOURCE_ETA_COMPARAND_FRAMES
            (br'''
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_APP] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_FRAME_WEAKEN THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_FRAME_NEW THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]])''',
             br'''
  MESON_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN;
   SOURCE_FRAME_APP;SOURCE_FRAME_NEW;SOURCE_FRAME_WEAKEN])'''),
            # SOURCE_CACHED_ETA_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let take x y k run =
    let bind = BETA_RULE (GEN_REWRITE_RULE I [SOURCE_CACHED_BIND_RUN] run) in
    X_CHOOSE_THEN x (X_CHOOSE_THEN y (fun pair ->
      let head,tail = CONJ_PAIR pair in k head tail)) bind in
  let instantiate_open run =
    let opened = GEN_REWRITE_RULE LAND_CONV [SOURCE_CACHED_BIND] run in
    REWRITE_RULE[SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND] opened in
  (* Lift the successful calls on this branch to the sum of their fuels. *)
  let rec bounds = function
    | [] -> failwith "empty eta trace"
    | [f] -> f,[SPEC f LE_REFL]
    | f::fs ->
      let total,le = bounds fs in
      let left = SPECL [f;total] LE_ADD and right = SPECL [f;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV [SOURCE_KNOT_PROOF_CALLS_MONOTONE;
      SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_INFER_FAMILY_MONOTONE] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect rules fs calls = function
    | [] ->
      let total,le = bounds fs in
      EXISTS_TAC total THEN REWRITE_TAC
        (SOURCE_ETA_CERT::SOURCE_BIND_INR::(rules @ map2 lift calls le))
    | run::runs ->
      let fuel = genvar `:num` in
      X_CHOOSE_THEN fuel (fun ev -> collect rules (fuel::fs) ((run,ev)::calls) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS] run) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let start flag = REWRITE_RULE[SOURCE_CACHED_ETA_CERT;flag] (f 4) in
    let reject flag =
      let answer,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_PURE_RUN] (start flag)) in
      REWRITE_TAC[answer;state;f 1;flag;SOURCE_ETA_CERT;SOURCE_FUEL_RUNS_PURE] in
    let proceed flag =
      let finish rules runs =
        REWRITE_TAC[SOURCE_FUEL_RUNS] THEN collect (flag::rules) [] [] runs in
      let stop valid rules runs run =
        let answer,state = CONJ_PAIR(REWRITE_RULE[SOURCE_CACHED_PURE_RUN] run) in
        REWRITE_TAC[answer;state;valid] THEN finish rules runs in
      let compare result runs rest k =
        let valid,test = CONJ_PAIR result in
        let branch cont eq = cont valid (SUBS[eq]test::runs) (REWRITE_RULE[eq] rest) in
        DISJ_CASES_THEN2 (branch k) (branch (fun ok -> stop ok []))
          (SPEC (rand(concl test)) BOOL_CASES_AX) in
      let forall_case valid frame runs run =
        let fr = List.nth(CONJUNCTS(call SOURCE_ETA_COMPARAND_FRAMES [f 2;f 3;frame])) in
        let verified ok runs rest check =
          take `ty:kexpr` `third:source_cached_state` (fun inf tail ->
            let good,more = CONJ_PAIR(call SOURCE_CACHED_INFER_RUN_LOCAL [f 0;ok;fr 2;inf]) in
            let inferred,ran = CONJ_PAIR more in
            let final,result = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL
              [f 0;good;inferred;fr 4;instantiate_open tail]) in
            REWRITE_TAC[final] THEN finish [check] (result::ran::runs))
            (REWRITE_RULE[check] rest) in
        let check_body ok runs rest =
          DISJ_CASES_THEN2 (verified ok runs rest)
            (fun check -> stop ok [check] runs (REWRITE_RULE[check] rest))
            (SPEC `source_verifiedChecks mode` BOOL_CASES_AX) in
        let check_domain ok runs rest =
          take `eb:bool` `after_body:source_cached_state` (fun cmp tail ->
            compare (call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;ok;fr 2;fr 3;cmp])
              runs tail check_body) (instantiate_open rest) in
        take `ok:bool` `after_domain:source_cached_state` (fun cmp tail ->
          compare (call SOURCE_CACHED_DEFEQ_RUN_LOCAL [f 0;valid;fr 1;fr 0;cmp])
            runs tail check_domain) run in
      take `tb:kexpr` `first:source_cached_state` (fun io rest ->
        let ready,more = CONJ_PAIR(call SOURCE_CACHED_IO_RUN_LOCAL [f 0;f 1;f 3;io]) in
        let frame,first = CONJ_PAIR more in
        take `wtb:kexpr` `second:source_cached_state` (fun whnf tail ->
          let valid,result = CONJ_PAIR(call SOURCE_CACHED_WHNF_RUN_LOCAL [f 0;ready;frame;whnf]) in
          let framed,second = CONJ_PAIR result in
          let split eq =
            let runs = [first;SUBS[eq]second] and run = REWRITE_RULE[eq] tail in
            if fst(dest_const(fst(strip_comb(rand(concl eq))))) = "EForall" then
              forall_case valid (SUBS[eq]framed) runs run
            else stop valid [] runs run in
          STRUCT_CASES_THEN split (ISPEC `wtb:kexpr` (cases "kexpr"))) rest) (start flag) in
    DISJ_CASES_THEN2 proceed reject (SPEC `source_neutral b` BOOL_CASES_AX)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_neutral b` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_ETA_CERT;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_ETA_CERT;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?tb first wtb second.source_cachedCallIO r d b st=INR(tb,first) /\
   source_cachedCallWhnf r d tb first=INR(wtb,second) /\
   (match wtb with EForall D B->source_cachedBind(source_cachedCallDefeq r d D A)(\ok.
     if ok then source_cachedBind(source_cachedInstOne body(EFVar d A)0)(\opened.
      source_cachedBind(source_cachedCallDefeq r(SUC d)opened(EApp b(EFVar d A)))(\eb.
       if eb then if source_verifiedChecks mode then
        source_cachedBind(source_cachedCallInfer r(SUC d)opened)(\ty.
         source_cachedBind(source_cachedInstOne B(EFVar d A)0)
          (source_cachedCallDefeq r(SUC d)ty))
       else source_cachedPure T else source_cachedPure F)) else source_cachedPure F)second
    | _->source_cachedPure F second)=INR(value,next)`
   (X_CHOOSE_THEN `tb:kexpr`(X_CHOOSE_THEN `first:source_cached_state`
    (X_CHOOSE_THEN `wtb:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_ETA_CERT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_frame d tb /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d b)tb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d wtb /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tb)wtb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `?D B.wtb=EForall D B` THENL
   [UNDISCH_TAC `?D B.wtb=EForall D B` THEN
    DISCH_THEN(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `B:kexpr` SUBST_ALL_TAC));
    SUBGOAL_THEN `value=F /\ next=second` STRIP_ASSUME_TAC THENL
     [STRUCT_CASES_TAC(ISPEC `wtb:kexpr`(cases "kexpr")) THEN
      RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(ISPECL[`\fuel.source_call_inferio(source_pureKnot mode fuel)env d b`;
     `\fuel.source_call_whnf(source_pureKnot mode fuel)env d tb`;
     `tb:kexpr`;`wtb:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE] THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_ETA_CERT;SOURCE_BIND_INR] THEN
    STRUCT_CASES_TAC(ISPEC `wtb:kexpr`(cases "kexpr")) THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d D /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 body) /\
   source_frame(SUC d)(EApp b(EFVar d A)) /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ETA_COMPARAND_FRAMES];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INST_ONE;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_PURE_RUN]) THEN
  REWRITE_TAC[SOURCE_ETA_CERT] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_INFER_FAMILY_MONOTONE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_CACHED_INFER_RUN_LOCAL;
   SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_INFER_FAMILY_MONOTONE])'''),
        ],
    ),
    'Source_cached_structural_equality': (
        '2a0e5c3f93ea81e268108d4a8265b73b47a06d7e47282068a9ff74b0e2e83f63',
        [
            # SOURCE_KNOT_STRUCTURAL_MONOTONE
            (br'''
  let io = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d e` and
      whnf = `\ty fuel.source_call_whnf(source_pureKnot mode fuel)env d ty` in
  let mono = REWRITE_RULE[ETA_AX;SOURCE_KNOT_PROOF_CALLS_MONOTONE]
    (BETA_RULE(ISPECL [io;whnf] SOURCE_FUEL_MONOTONE_BIND)) in
  let refine th = REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[th;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES] in
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_TYPE_WHNF] THEN MATCH_ACCEPT_TAC mono;
    refine SOURCE_STRUCT_ETA_WITH_REFINES;
    refine SOURCE_STRUCT_ETA_CERT_REFINES;
    refine SOURCE_STRUCT_UNIT_CERT_REFINES;
    refine SOURCE_STUCK_IRREL_REFINES])''',
             br'''
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_TYPE_WHNF] THEN
    MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[SOURCE_STRUCT_ETA_WITH_REFINES;
     SOURCE_STRUCT_ETA_CERT_REFINES;SOURCE_STRUCT_UNIT_CERT_REFINES;
     SOURCE_STUCK_IRREL_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]])'''),
            # SOURCE_CACHED_TYPE_WHNF_SIMULATION
            (br'''
  let io = `\fuel.source_call_inferio(source_pureKnot mode fuel)env d e` and
      whnf = `\ty fuel.source_call_whnf(source_pureKnot mode fuel)env d ty` in
  let runs = REWRITE_RULE[ETA_AX;SOURCE_KNOT_PROOF_CALLS_MONOTONE]
    (BETA_RULE(ISPECL [io;whnf] SOURCE_FUEL_RUNS_BIND)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_TYPE_WHNF;SOURCE_CACHED_BIND_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ty:kexpr`
      (X_CHOOSE_THEN `first:source_cached_state` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `e:kexpr`;`st:source_cached_state`;`ty:kexpr`;`first:source_cached_state`]
    SOURCE_CACHED_IO_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
    `ty:kexpr`;`first:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_TYPE_WHNF;runs] THEN
  EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[])''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_TYPE_WHNF;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty first.source_cachedCallIO r d e st=INR(ty,first) /\
   source_cachedCallWhnf r d ty first=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_frame d ty /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d e)ty`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d ty)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ORIGINAL_TYPE_WHNF;SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE] THEN
  ASM_MESON_TAC[])'''),
            # SOURCE_STRUCTURAL_COMPARAND_FRAMES
            (br'''
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let args e frame = CONJUNCT2(EQ_MP
      (REWRITE_RULE[MKAPPN_GETAPP]
        (SPECL[mk_comb(`getAppArgs`,e);`d:num`;mk_comb(`getAppFn`,e)] SOURCE_FRAME_MKAPPN))
      frame) in
    let pieces = MATCH_MP (ISPECL[`n:num`;`source_frame d`;`getAppArgs a`]
      RULE_ALL_TAKE_DROP) (args `a:kexpr` (f 0)) in
    REWRITE_TAC[pieces;args `wtb:kexpr` (f 2);ALL_MAP;o_DEF;SOURCE_FRAME_PROJ;f 1;ALL_T]))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs a) /\ ALL(source_frame d)(getAppArgs wtb)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_SIMP_TAC[RULE_ALL_TAKE_DROP;ALL_MAP;SOURCE_FRAME_PROJ;ALL_T])'''),
            # SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let split ty tm k =
    STRUCT_CASES_THEN (fun eq -> ASSUME_TAC eq THEN k eq) (ISPEC tm (cases ty)) in
  let tag th = fst(dest_const(fst(strip_comb(rand(concl th))))) in
  let take x y k = X_CHOOSE_THEN x (X_CHOOSE_THEN y k) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let tower = CONJUNCT1(CONJUNCT2(call SOURCE_INDEXED_MAJOR_GUARDS_EQ [f 0;f 1])) in
    let run = REWRITE_RULE[SOURCE_CACHED_STRUCT_ETA_WITH;f 0;tower](f 7) in
    let finish eqs ok res =
      REWRITE_TAC (SOURCE_STRUCT_ETA_WITH::SOURCE_BIND_INR::SOURCE_FUEL_RUNS_PURE::
        ok::res::eqs) in
    let stop eqs = finish eqs (f 3) (REWRITE_RULE(SOURCE_CACHED_PURE_RUN::eqs)run) in
    let guard eqs k =
      let test = fst(dest_cond(rator(lhand(concl(REWRITE_RULE eqs run))))) in
      DISJ_CASES_THEN2 (fun yes -> k (yes::eqs)) (fun no -> stop (no::eqs))
        (SPEC test BOOL_CASES_AX) in
    let lookup e name eqs k =
      split "kexpr" e (fun head ->
        if tag head <> "EConst" then stop (head::eqs)
        else
          let c = hd(snd(strip_comb(rand(concl head)))) in
          split "option" (mk_comb(`Env_find (env:kenv)`,c)) (fun choice ->
            if tag choice = "NONE" then stop (choice::head::eqs)
            else split "constant_info" (rand(rand(concl choice))) (fun decl ->
              let more = decl::choice::head::eqs in
              if tag decl <> name then stop more
              else guard more (k c (snd(strip_comb(rand(concl decl)))))))) in
    let compare tn fields eqs =
      let caps = List.nth fields 1 in
      let values = SPECL [`d:num`;`a:kexpr`;`b:kexpr`;`wtb:kexpr`;
        mk_comb(`caps_etaParams`,caps);tn;mk_comb(`caps_etaFields`,caps)]
        SOURCE_STRUCTURAL_COMPARAND_FRAMES in
      let valid = List.nth(CONJUNCTS(call values [f 4;f 5;f 6])) in
      let compare ok xs ys step =
        CONJ_PAIR(call SOURCE_CACHED_DEFEQ_LIST_SIMULATION [f 2;ok;valid xs;valid ys;step]) in
      let family proof = rand(rator(concl proof)) in
      let params ok lift body =
        let first,more = CONJ_PAIR body in
        let ok2,params_run = compare ok 0 2 first in
        let runs choice = SUBS[choice]params_run in
        let end_now no =
          let answer,state = CONJ_PAIR(REWRITE_RULE[no;SOURCE_CACHED_PURE_RUN]more) in
          REWRITE_TAC[answer;state;ok2;SOURCE_FUEL_RUNS] THEN
          X_CHOOSE_THEN `n:num` (fun success ->
            EXISTS_TAC `n:num` THEN
            REWRITE_TAC(SOURCE_STRUCT_ETA_WITH::SOURCE_BIND_INR::success::lift::eqs))
            (REWRITE_RULE[SOURCE_FUEL_RUNS](runs no)) in
        let again yes =
          take `projections:kexpr list` `psout:source_cached_state` (fun parts ->
            let pure,last = CONJ_PAIR parts in
            let nodes = REWRITE_RULE[SOURCE_CACHED_PROJ_NODES_EXACT;SOURCE_CACHED_PURE_RUN]pure in
            let final,tail = compare ok2 1 3 (REWRITE_RULE[nodes]last) in
            let left = runs yes in
            let both = ISPECL [family left;family tail;`T`;`value:bool`]
              SOURCE_FUEL_RUNS_COMMON in
            REWRITE_TAC[final;SOURCE_FUEL_RUNS] THEN MP_TAC both THEN
            REWRITE_TAC[SOURCE_KNOT_DEFEQ_LIST_MONOTONE;left;tail] THEN
            DISCH_THEN(X_CHOOSE_THEN `n:num` (fun success ->
              EXISTS_TAC `n:num` THEN
              REWRITE_TAC(SOURCE_STRUCT_ETA_WITH::SOURCE_BIND_INR::success::lift::eqs))))
            (REWRITE_RULE[yes;SOURCE_CACHED_BIND_RUN]more) in
        DISJ_CASES_THEN2 again end_now (SPEC `ps:bool` BOOL_CASES_AX) in
      take `levels:bool option` `first:source_cached_state` (fun data ->
        let read,more = CONJ_PAIR data in
        let levels,ok = CONJ_PAIR(call SOURCE_CACHED_EQUIV_LIST_CORRECT [f 3;read]) in
        take `ul:bool` `second:source_cached_state` (fun part ->
          let check,last = CONJ_PAIR part in
          let next,lift = CONJ_PAIR(CONJUNCT2(call SOURCE_CACHED_LIFT_FUELED_RUN
            [ok;REWRITE_RULE[levels]check])) in
          DISJ_CASES_THEN2
            (fun yes -> take `ps:bool` `third:source_cached_state`
              (params next (SUBS[yes]lift)) (REWRITE_RULE[yes;SOURCE_CACHED_BIND_RUN]last))
            (fun no -> finish (SUBS[no]lift::eqs) next
              (REWRITE_RULE[no;SOURCE_CACHED_PURE_RUN]last))
            (SPEC `ul:bool` BOOL_CASES_AX)) (REWRITE_RULE[SOURCE_CACHED_BIND_RUN]more))
        (REWRITE_RULE(SOURCE_CACHED_BIND_RUN::eqs)run) in
    lookup `getAppFn a` "CICtor" [] (fun _ _ eqs ->
      lookup `getAppFn wtb` "CIIndAll" eqs compare)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!tn nf.source_indexedTowerSlots fe tn nf=source_towerSlotsAll env tn nf`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_MAJOR_GUARDS_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_STRUCT_ETA_WITH;
   SOURCE_CACHED_PROJ_NODES_EXACT;SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]) THEN
  REWRITE_TAC[SOURCE_STRUCT_ETA_WITH] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[])) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_DEFEQ_LIST_MONOTONE;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN;
   SOURCE_CACHED_DEFEQ_LIST_SIMULATION;SOURCE_STRUCTURAL_COMPARAND_FRAMES;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_BIND_INR])'''),
            # SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE
            (br'''
  REWRITE_TAC[SOURCE_STRUCT_ETA_CERT;SOURCE_STRUCT_UNIT_CERT;
   SOURCE_ORIGINAL_TYPE_WHNF;SOURCE_ORIGINAL_BIND_ASSOC;ETA_AX])''',
             br'''
  REWRITE_TAC[SOURCE_STRUCT_ETA_CERT;SOURCE_STRUCT_UNIT_CERT;
   SOURCE_ORIGINAL_TYPE_WHNF;SOURCE_ORIGINAL_BIND_ASSOC])'''),
            # SOURCE_CACHED_STRUCT_ETA_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let family proof = rand(rator(concl proof)) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let eq = MATCH_MP (SPECL[`fe:source_indexed_env`;`env:kenv`;`a:kexpr`]
      SOURCE_INDEXED_ETA_SHAPE_EQ) (f 0) in
    let run = REWRITE_RULE[SOURCE_CACHED_STRUCT_ETA_CERT;eq] (f 6) in
    let stop no =
      let answer,state = CONJ_PAIR(REWRITE_RULE[no;SOURCE_CACHED_PURE_RUN]run) in
      REWRITE_TAC[SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE;no;answer;state;f 3;
        SOURCE_FUEL_RUNS_PURE] in
    let go yes =
      X_CHOOSE_THEN `wtb:kexpr` (X_CHOOSE_THEN `first:source_cached_state` (fun trace ->
        let read,step = CONJ_PAIR trace in
        let post,more = CONJ_PAIR(call SOURCE_CACHED_TYPE_WHNF_SIMULATION
          [f 2;f 3;f 5;read]) in
        let fr,left = CONJ_PAIR more in
        let final,right = CONJ_PAIR(call SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION
          [f 0;f 1;f 2;post;f 4;f 5;fr;step]) in
        let both = ISPECL [family left;family right;`wtb:kexpr`;`value:bool`]
          SOURCE_FUEL_RUNS_COMMON in
        REWRITE_TAC[final;SOURCE_FUEL_RUNS;SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE;yes] THEN
        MP_TAC both THEN REWRITE_TAC[SOURCE_KNOT_STRUCTURAL_MONOTONE;left;right] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` (fun success ->
          EXISTS_TAC `n:num` THEN REWRITE_TAC[SOURCE_BIND_INR;success]))))
        (REWRITE_RULE[yes;SOURCE_CACHED_BIND_RUN]run) in
    DISJ_CASES_THEN2 go stop (SPEC `source_etaCtorShape env a` BOOL_CASES_AX)))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedEtaCtorShape fe a=source_etaCtorShape env a` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_ETA_SHAPE_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_STRUCT_ETA_CERT;SOURCE_CACHED_BIND_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE] THEN
  ASM_CASES_TAC `source_etaCtorShape env a` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_STRUCTURAL_MONOTONE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_TYPE_WHNF_SIMULATION;SOURCE_CACHED_STRUCT_ETA_WITH_SIMULATION;
   SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE])'''),
            # SOURCE_CACHED_STRUCT_UNIT_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  let split ty tm k =
    STRUCT_CASES_THEN (fun eq -> ASSUME_TAC eq THEN k eq) (ISPEC tm (cases ty)) in
  let tag th = fst(dest_const(fst(strip_comb(rand(concl th))))) in
  (* Lift the two type normalizations and any final comparison to one fuel. *)
  let rec bounds = function
    | [] -> failwith "empty type trace"
    | [n] -> n,[SPEC n LE_REFL]
    | n::ns ->
      let total,le = bounds ns in
      let left = SPECL [n;total] LE_ADD and right = SPECL [n;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV
      [SOURCE_KNOT_STRUCTURAL_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect eqs ns proofs = function
    | [] ->
      let total,le = bounds ns in
      EXISTS_TAC total THEN REWRITE_TAC (SOURCE_BIND_INR::eqs @ map2 lift proofs le)
    | run::runs ->
      let n = genvar `:num` in
      X_CHOOSE_THEN n (fun ev -> collect eqs (n::ns) ((run,ev)::proofs) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS]run) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let finish eqs runs ok =
      CONJ_TAC THENL [ACCEPT_TAC ok;ALL_TAC] THEN
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE] THEN
      collect eqs [] [] runs in
    let pure eqs runs ok res =
      let answer,state = CONJ_PAIR(REWRITE_RULE(SOURCE_CACHED_PURE_RUN::eqs) res) in
      REWRITE_TAC[answer;state] THEN finish eqs runs ok in
    let read frame ready run =
      let ok,post = CONJ_PAIR(call SOURCE_CACHED_TYPE_WHNF_SIMULATION
        [f 1;ready;frame;run]) in
      let out,runs = CONJ_PAIR post in ok,out,runs in
    let first trace =
      let left,rest = CONJ_PAIR trace in
      let ok,fa,ra = read (f 3) (f 2) left in
      let second eqs trace =
        let right,tail = CONJ_PAIR trace in
        let post,fb,rb = read (f 4) ok right in
        split "kexpr" `wtb:kexpr` (fun ctor ->
          if tag ctor = "EForall" then pure (ctor::eqs) [ra;rb] post tail
          else
            let compare = REWRITE_RULE[ctor]tail in
            let final,rc = CONJ_PAIR(call SOURCE_CACHED_DEFEQ_RUN_LOCAL
              [f 1;post;fa;SUBS[ctor]fb;compare]) in
            finish (ctor::eqs) [ra;rb;rc] final) in
      let stop eqs = pure eqs [ra] ok rest in
      split "kexpr" `getAppFn wta` (fun head ->
        if tag head <> "EConst" then stop [head]
        else
          let tn = hd(snd(strip_comb(rand(concl head)))) in
          let lookup = mk_comb(`Env_find (env:kenv)`,tn) in
          split "option" lookup (fun choice ->
            if tag choice = "NONE" then stop [choice;head]
            else split "constant_info" (rand(rand(concl choice))) (fun decl ->
              let eqs = [decl;choice;head] in
              if tag decl <> "CIIndAll" then stop eqs
              else
                let branch = REWRITE_RULE eqs rest in
                let guard = fst(dest_cond(rator(lhand(concl branch)))) in
                DISJ_CASES_THEN2
                  (fun yes -> X_CHOOSE_THEN `wtb:kexpr`
                    (X_CHOOSE_THEN `second:source_cached_state` (second (yes::eqs)))
                    (REWRITE_RULE[yes;SOURCE_CACHED_BIND_RUN]branch))
                  (fun no -> stop (no::eqs)) (SPEC guard BOOL_CASES_AX)))) in
    X_CHOOSE_THEN `wta:kexpr` (X_CHOOSE_THEN `first:source_cached_state` first)
      (REWRITE_RULE[SOURCE_CACHED_STRUCT_UNIT_CERT;f 0;SOURCE_CACHED_BIND_RUN](f 5))))''',
             br'''
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_STRUCT_UNIT_CERT;SOURCE_CACHED_BIND_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_STRUCTURAL_DECOMPOSE] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_TYPE_WHNF_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL;
   SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE])'''),
            # SOURCE_CACHED_STUCK_IRREL_SIMULATION
            (br'''
  let call th facts = MATCH_MP th (end_itlist CONJ facts) in
  SUBGOAL_THEN `!mode env d a b.source_fuelMonotone
   (\fuel.source_proofIrrel(source_pureKnot mode fuel)env d a b)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_PROOF_IRREL_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES];ALL_TAC] THEN
  POP_ASSUM(fun irrel ->
  let rec bounds = function
    | [] -> failwith "empty certificate trace"
    | [n] -> n,[SPEC n LE_REFL]
    | n::ns ->
      let total,le = bounds ns in
      let left = SPECL [n;total] LE_ADD and right = SPECL [n;total] LE_ADDR in
      rand(concl left),left::map (fun h -> MATCH_MP LE_TRANS (CONJ h right)) le in
  let lift (run,ev) le =
    let family = rand(rator(concl run)) in
    let def = ISPEC family SOURCE_FUEL_MONOTONE in
    let mono = EQT_ELIM (REWRITE_CONV
      [SOURCE_KNOT_STRUCTURAL_MONOTONE;irrel] (lhand(concl def))) in
    MATCH_MP (BETA_RULE(EQ_MP def mono)) (CONJ le ev) in
  let rec collect eqs ns proofs = function
    | [] ->
      let total,le = bounds ns in
      EXISTS_TAC total THEN REWRITE_TAC (SOURCE_BIND_INR::eqs @ map2 lift proofs le)
    | run::runs ->
      let n = genvar `:num` in
      X_CHOOSE_THEN n (fun ev -> collect eqs (n::ns) ((run,ev)::proofs) runs)
        (REWRITE_RULE[SOURCE_FUEL_RUNS]run) in
  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->
    let f = List.nth(CONJUNCTS inputs) in
    let finish runs ok =
      CONJ_TAC THENL [ACCEPT_TAC ok;ALL_TAC] THEN
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_STUCK_IRREL] THEN collect [] [] [] runs in
    let last ok runs tail =
      let final,run = CONJ_PAIR(call SOURCE_CACHED_PROOF_IRREL_SIMULATION
        [f 2;ok;f 4;f 5;tail]) in
      finish (run::runs) final in
    let step flag state th facts next ok runs trace =
      X_CHOOSE_THEN flag (X_CHOOSE_THEN state (fun parts ->
        let check,more = CONJ_PAIR parts in
        let post,run = CONJ_PAIR(call th (facts ok @ [check])) in
        let results choice = SUBS[choice]run::runs in
        DISJ_CASES_THEN2
          (fun yes ->
            let answer,state = CONJ_PAIR(REWRITE_RULE[yes;SOURCE_CACHED_PURE_RUN]more) in
            REWRITE_TAC[answer;state] THEN finish (results yes) post)
          (fun no -> next post (results no) (REWRITE_RULE[no]more))
          (SPEC flag BOOL_CASES_AX)))
        (REWRITE_RULE[SOURCE_CACHED_BIND_RUN]trace) in
    let unit = step `eu:bool` `third:source_cached_state`
      SOURCE_CACHED_STRUCT_UNIT_SIMULATION (fun ok -> [f 0;f 2;ok;f 4;f 5]) last in
    let eta x y ok = [f 0;f 1;f 2;ok;f x;f y] in
    let right = step `eb:bool` `second:source_cached_state`
      SOURCE_CACHED_STRUCT_ETA_SIMULATION (eta 5 4) unit in
    step `ea:bool` `first:source_cached_state`
      SOURCE_CACHED_STRUCT_ETA_SIMULATION (eta 4 5) right
      (f 3) [] (REWRITE_RULE[SOURCE_CACHED_STUCK_IRREL](f 6)))))''',
             br'''
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_STUCK_IRREL;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_STUCK_IRREL] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_STRUCT_ETA_SIMULATION;SOURCE_CACHED_STRUCT_UNIT_SIMULATION;
   SOURCE_CACHED_PROOF_IRREL_SIMULATION;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;
   SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;SOURCE_KNOT_STRUCTURAL_MONOTONE;
   SOURCE_PROOF_IRREL_REFINES;SOURCE_FUEL_MONOTONE;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES])'''),
        ],
    ),
}
