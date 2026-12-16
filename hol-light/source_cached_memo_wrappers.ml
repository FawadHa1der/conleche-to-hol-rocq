(* CoreC.memoEI and memoBI at extensional state. A miss stores into the
   state returned by its body, retaining every recursive write. The body
   refinement hypotheses below are local induction rules, not premises in
   the operations or a completed checker endpoint. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_knot;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_cached_memo_updates;;
let SOURCE_CACHED_MEMO_UNARY = new_definition
 `source_cachedMemoUnary lane body d e st=
   match source_modeUnary lane(source_cachedActive st)e with
     SOME value -> INR(value,st)
    | NONE -> source_bind(body d e st)(\answer.
      INR(FST answer,source_cachedSetActive
       (source_modeStoreUnary lane e(FST answer)(source_cachedActive(SND answer)))(SND answer)))`;;
let SOURCE_CACHED_MEMO_BINARY = new_definition
 `source_cachedMemoBinary body d a b st=
   match source_modeBinary(source_cachedActive st)(a,b) with
     SOME value -> INR(value,st)
    | NONE -> source_bind(body d a b st)(\answer.
      INR(FST answer,source_cachedSetActive
       (source_modeStoreBinary a b(FST answer)(source_cachedActive(SND answer)))(SND answer)))`;;
let SOURCE_CACHED_MEMO_UNARY_RUN = prove
 (`!lane body d e st value next.
   source_cachedMemoUnary lane body d e st=INR(value,next) <=>
   (source_modeUnary lane(source_cachedActive st)e=SOME value /\ next=st) \/
   (source_modeUnary lane(source_cachedActive st)e=NONE /\
    ?after. body d e st=INR(value,after) /\
     next=source_cachedSetActive(source_modeStoreUnary lane e value(source_cachedActive after))after)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_MEMO_UNARY] THEN
  STRUCT_CASES_TAC(ISPEC `source_modeUnary lane(source_cachedActive st)e`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  (fun (_,w as g) -> if not (is_exists(lhand w)) then MESON_TAC[] g else
   (EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,both = CONJ_PAIR facts in
        let same,written = CONJ_PAIR both in
        EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(SUBS [same] (CONJ call (SYM written))))));
      DISCH_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,written = CONJ_PAIR facts in
        EXISTS_TAC `value:kexpr` THEN EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(CONJ call (CONJ (REFL `value:kexpr`) (SYM written)))))])g));;
let SOURCE_CACHED_MEMO_BINARY_RUN = prove
 (`!body d a b st value next.
   source_cachedMemoBinary body d a b st=INR(value,next) <=>
   (source_modeBinary(source_cachedActive st)(a,b)=SOME value /\ next=st) \/
   (source_modeBinary(source_cachedActive st)(a,b)=NONE /\
    ?after. body d a b st=INR(value,after) /\
     next=source_cachedSetActive(source_modeStoreBinary a b value(source_cachedActive after))after)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_MEMO_BINARY] THEN
  STRUCT_CASES_TAC(ISPEC `source_modeBinary(source_cachedActive st)(a,b)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";injectivity "option";
    distinctness "option";PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN
  (fun (_,w as g) -> if not (is_exists(lhand w)) then MESON_TAC[] g else
   (EQ_TAC THENL
     [DISCH_THEN(CHOOSE_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,both = CONJ_PAIR facts in
        let same,written = CONJ_PAIR both in
        EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(SUBS [same] (CONJ call (SYM written))))));
      DISCH_THEN(X_CHOOSE_THEN `after:source_cached_state` (fun facts ->
        let call,written = CONJ_PAIR facts in
        EXISTS_TAC `value:bool` THEN EXISTS_TAC `after:source_cached_state` THEN
        ACCEPT_TAC(CONJ call (CONJ (REFL `value:bool`) (SYM written)))))])g));;
let SOURCE_CACHED_MEMO_UNARY_FROM_BODY = prove
 (`!lane mode env body d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedOK mode env st /\ source_frame d e /\
   (!answer after. body d e st=INR(answer,after) ==>
     source_cachedOK mode env after /\
     ?fuel. source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e=INR answer) /\
   source_cachedMemoUnary lane body d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel. source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun fields ->
    let part = List.nth (CONJUNCTS fields) in
    let scoped th = CONJUNCT1(REWRITE_RULE[SOURCE_FRAME] th) in
    let finish ok fuel run =
      let frame = MATCH_MP SOURCE_CACHED_UNARY_FRAMES
        (end_itlist CONJ [part 0;part 2;part 3;part 5;run]) in
      REPEAT CONJ_TAC THENL [ACCEPT_TAC ok;ACCEPT_TAC frame;EXISTS_TAC fuel THEN ACCEPT_TAC run] in
    let hit facts =
      let found,same = CONJ_PAIR facts in
      let active = List.nth (CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_OK] (part 4))) 3 in
      let backed = MATCH_MP SOURCE_CACHED_UNARY_HIT
        (end_itlist CONJ [active;found;scoped(part 5)]) in
      SUBST1_TAC same THEN X_CHOOSE_THEN `fuel:num` (finish (part 4) `fuel:num`) backed in
    let miss facts =
      X_CHOOSE_THEN `after:source_cached_state` (fun data ->
        let call,stored = CONJ_PAIR data in
        let ok,body = CONJ_PAIR (MATCH_MP (part 6) call) in
        let updated = MATCH_MP SOURCE_CACHED_STORE_UNARY_BODY
          (end_itlist CONJ [part 0;part 1;part 2;part 3;ok;part 5;body]) in
        SUBST1_TAC stored THEN X_CHOOSE_THEN `fuel:num` (fun run ->
          finish updated `SUC fuel` (REWRITE_RULE[GSYM SOURCE_CACHED_UNARY_KNOT_SUC] run)) body)
        (CONJUNCT2 facts) in
    DISJ_CASES_THEN2 hit miss (REWRITE_RULE[SOURCE_CACHED_MEMO_UNARY_RUN] (part 7))));;
let SOURCE_CACHED_MEMO_BINARY_FROM_BODY = prove
 (`!mode env body d a b st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_projectionScoped env /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   (!answer after. body d a b st=INR(answer,after) ==>
     source_cachedOK mode env after /\
     ?fuel. source_defeqBody mode(source_pureKnot mode fuel)env d a b=INR answer) /\
   source_cachedMemoBinary body d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel. source_call_defeq(source_pureKnot mode fuel)env d a b=INR value`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun fields ->
    let part = List.nth (CONJUNCTS fields) in
    let scoped th = CONJUNCT1(REWRITE_RULE[SOURCE_FRAME] th) in
    let finish ok fuel run =
      CONJ_TAC THENL [ACCEPT_TAC ok;EXISTS_TAC fuel THEN ACCEPT_TAC run] in
    let hit facts =
      let found,same = CONJ_PAIR facts in
      let active = List.nth (CONJUNCTS(REWRITE_RULE[SOURCE_CACHED_OK] (part 4))) 3 in
      let backed = MATCH_MP SOURCE_CACHED_BINARY_HIT
        (end_itlist CONJ [active;found;scoped(part 5);scoped(part 6)]) in
      SUBST1_TAC same THEN X_CHOOSE_THEN `fuel:num` (finish (part 4) `fuel:num`) backed in
    let miss facts =
      X_CHOOSE_THEN `after:source_cached_state` (fun data ->
        let call,stored = CONJ_PAIR data in
        let ok,body = CONJ_PAIR (MATCH_MP (part 7) call) in
        let updated = MATCH_MP SOURCE_CACHED_STORE_BINARY_BODY
          (end_itlist CONJ [part 0;part 1;part 2;part 3;ok;part 5;part 6;body]) in
        SUBST1_TAC stored THEN X_CHOOSE_THEN `fuel:num` (fun run ->
          finish updated `SUC fuel` (REWRITE_RULE[GSYM SOURCE_KNOT_DEFEQ_SLOT] run)) body)
        (CONJUNCT2 facts) in
    DISJ_CASES_THEN2 hit miss (REWRITE_RULE[SOURCE_CACHED_MEMO_BINARY_RUN] (part 8))));;
let source_cached_memo_wrappers_theorems=[
 "SOURCE_CACHED_MEMO_UNARY_RUN",SOURCE_CACHED_MEMO_UNARY_RUN;
 "SOURCE_CACHED_MEMO_BINARY_RUN",SOURCE_CACHED_MEMO_BINARY_RUN;
 "SOURCE_CACHED_MEMO_UNARY_FROM_BODY",SOURCE_CACHED_MEMO_UNARY_FROM_BODY;
 "SOURCE_CACHED_MEMO_BINARY_FROM_BODY",SOURCE_CACHED_MEMO_BINARY_FROM_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED MEMO WRAPPERS VERIFIED] %s\n%!" name)source_cached_memo_wrappers_theorems;;
