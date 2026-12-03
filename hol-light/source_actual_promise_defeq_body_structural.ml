(* Source-only draft: not compiled or kernel checked.
   Actual structure-eta/unit reads and their ordered fallback. The shape
   precheck and certificate retain their separate constructor reads.
   Projection slots are forced in source_indices order only after every
   preceding capability/name/arity/universe guard succeeds. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_comparison_lists;;
open Source_cached_major_rescue;;
open Source_cached_structural_equality;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_major_reads;;
open Source_actual_promise_infer_body_reads;;
open Source_actual_promise_iota_firing;;
open Source_actual_promise_defeq_body_ops;;

let SOURCE_PROMISE_DEFEQ_ETA_CTOR_SHAPE = new_definition
 `source_promiseDefeqEtaCtorShape fe size sync actor a=
   match getAppFn a with EConst c us ->
    source_promiseBind(source_promiseFindCached fe size sync actor c)(\info.
     source_promiseLift(source_cachedPure(match info with
      SOME(CICtor cv np nf)->LENGTH(getAppArgs a)=np+nf | _->F)))
   | _->source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_ETA_CTOR_SHAPE_REFINES = prove
 (`!fe size sync actor a.source_promiseRefines size sync
   (source_promiseDefeqEtaCtorShape fe size sync actor a)
   (\slots.source_cachedPure(source_indexedEtaCtorShape(source_promiseIndex fe slots)a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_ETA_CTOR_SHAPE;
   SOURCE_INDEXED_ETA_CTOR_SHAPE] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES]);;

let SOURCE_PROMISE_DEFEQ_TOWER_SLOTS = new_definition
 `source_promiseDefeqTowerSlots fe size sync actor tn nf=
   source_promiseProjGuards(source_indices nf)fe size sync actor tn(\entry.~(entry=NONE))`;;
let SOURCE_PROMISE_DEFEQ_TOWER_SLOTS_REFINES = prove
 (`!fe size sync actor tn nf.source_promiseRefines size sync
   (source_promiseDefeqTowerSlots fe size sync actor tn nf)
   (\slots.source_cachedPure(source_indexedTowerSlots(source_promiseIndex fe slots)tn nf))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_TOWER_SLOTS;
   SOURCE_INDEXED_TOWER_SLOTS] THEN MATCH_ACCEPT_TAC SOURCE_PROMISE_PROJ_GUARDS_REFINES);;

let SOURCE_PROMISE_DEFEQ_STRUCT_ETA_WITH = new_definition
 `source_promiseDefeqStructEtaWith fe size sync actor eq d a b wtb=
   match getAppFn a with EConst c us ->
    source_promiseBind(source_promiseFindCached fe size sync actor c)(\ci.
     match ci with SOME(CICtor cvc cnP cnF) ->
      if LENGTH(getAppArgs a)=cnP+cnF then
       (match getAppFn wtb with EConst tn vs ->
        source_promiseBind(source_promiseFindCached fe size sync actor tn)(\ti.
         match ti with SOME(CIIndAll cvT caps) ->
          if caps_eta caps /\ caps_etaCtor caps=c /\ ~MEM tn source_reservedBasisNames /\
           ~MEM c source_reservedBasisNames /\ LENGTH(getAppArgs wtb)=caps_etaParams caps /\
           LENGTH vs=LENGTH(cv_lparams cvT) /\ cv_lparams cvc=cv_lparams cvT then
           source_promiseBind(source_promiseDefeqTowerSlots fe size sync actor tn(caps_etaFields caps))
            (\tower.if tower then
             source_promiseBind(source_promiseLift(source_cachedEquivList us vs))(\levels.
              source_promiseBind(source_promiseLift(source_cachedLiftFueled SourceUniverseMismatch levels))
               (\ul.if ul then
                source_promiseBind(source_promiseDefeqList(rule_take(caps_etaParams caps)(getAppArgs a))eq d(getAppArgs wtb))
                 (\ps.if ps then
                  source_promiseBind(source_promiseLift(source_cachedProjNodes(source_indices(caps_etaFields caps))tn b))
                   (source_promiseDefeqList(rule_drop(caps_etaParams caps)(getAppArgs a))eq d)
                  else source_promiseLift(source_cachedPure F))
                else source_promiseLift(source_cachedPure F)))
             else source_promiseLift(source_cachedPure F))
          else source_promiseLift(source_cachedPure F)
         | _->source_promiseLift(source_cachedPure F))
        | _->source_promiseLift(source_cachedPure F))
      else source_promiseLift(source_cachedPure F)
     | _->source_promiseLift(source_cachedPure F))
   | _->source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_STRUCT_ETA_WITH_REFINES = prove
 (`!fe size sync actor eq r d a b wtb.
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqStructEtaWith fe size sync actor eq d a b wtb)
    (\slots.source_cachedStructEtaWith(r slots)(source_promiseIndex fe slots)d a b wtb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_STRUCT_ETA_WITH;SOURCE_CACHED_STRUCT_ETA_WITH] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES;
   SOURCE_PROMISE_DEFEQ_TOWER_SLOTS_REFINES;SOURCE_PROMISE_DEFEQ_LIST_REFINES]);;

let SOURCE_PROMISE_DEFEQ_STRUCT_ETA_CERT = new_definition
 `source_promiseDefeqStructEtaCert fe size sync actor io wh eq d a b=
   source_promiseBind(source_promiseDefeqEtaCtorShape fe size sync actor a)(\shape.
    if shape then source_promiseBind(source_promiseDefeqTypeWhnf io wh d b)
     (source_promiseDefeqStructEtaWith fe size sync actor eq d a b)
    else source_promiseLift(source_cachedPure F))`;;
let SOURCE_PROMISE_DEFEQ_STRUCT_ETA_CERT_REFINES = prove
 (`!fe size sync actor io wh eq r d a b.
   (!d x.source_promiseRefines size sync(io d x)(\slots.source_cachedCallIO(r slots)d x)) /\
   (!d x.source_promiseRefines size sync(wh d x)(\slots.source_cachedCallWhnf(r slots)d x)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqStructEtaCert fe size sync actor io wh eq d a b)
    (\slots.source_cachedStructEtaCert(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_STRUCT_ETA_CERT;SOURCE_CACHED_STRUCT_ETA_CERT] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_ETA_CTOR_SHAPE_REFINES;
   SOURCE_PROMISE_DEFEQ_TYPE_WHNF_REFINES;SOURCE_PROMISE_DEFEQ_STRUCT_ETA_WITH_REFINES]);;

let SOURCE_PROMISE_DEFEQ_STRUCT_UNIT_CERT = new_definition
 `source_promiseDefeqStructUnitCert fe size sync actor io wh eq d a b=
   source_promiseBind(source_promiseDefeqTypeWhnf io wh d a)(\wta.
    match getAppFn wta with EConst tn us ->
     source_promiseBind(source_promiseFindCached fe size sync actor tn)(\info.
      match info with SOME(CIIndAll cvT caps) ->
       if caps_unitlike caps /\ ~MEM tn source_reservedBasisNames /\
        LENGTH(getAppArgs wta)=caps_unitParams caps /\ LENGTH us=LENGTH(cv_lparams cvT) then
         source_promiseBind(source_promiseDefeqTypeWhnf io wh d b)(\wtb.
          match wtb with EForall A B->source_promiseLift(source_cachedPure F)
           | _->eq d wta wtb)
       else source_promiseLift(source_cachedPure F)
      | _->source_promiseLift(source_cachedPure F))
    | _->source_promiseLift(source_cachedPure F))`;;
let SOURCE_PROMISE_DEFEQ_STRUCT_UNIT_CERT_REFINES = prove
 (`!fe size sync actor io wh eq r d a b.
   (!d x.source_promiseRefines size sync(io d x)(\slots.source_cachedCallIO(r slots)d x)) /\
   (!d x.source_promiseRefines size sync(wh d x)(\slots.source_cachedCallWhnf(r slots)d x)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqStructUnitCert fe size sync actor io wh eq d a b)
    (\slots.source_cachedStructUnitCert(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_STRUCT_UNIT_CERT;SOURCE_CACHED_STRUCT_UNIT_CERT] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_TYPE_WHNF_REFINES;
   SOURCE_PROMISE_FIND_CACHED_REFINES]);;

let SOURCE_PROMISE_DEFEQ_STUCK_IRREL = new_definition
 `source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b=
   source_promiseBind(source_promiseDefeqStructEtaCert fe size sync actor io wh eq d a b)
    (\ea.if ea then source_promiseLift(source_cachedPure T) else
     source_promiseBind(source_promiseDefeqStructEtaCert fe size sync actor io wh eq d b a)
      (\eb.if eb then source_promiseLift(source_cachedPure T) else
       source_promiseBind(source_promiseDefeqStructUnitCert fe size sync actor io wh eq d a b)
        (\eu.if eu then source_promiseLift(source_cachedPure T) else source_promiseProofIrrel io wh d a b)))`;;
let SOURCE_PROMISE_DEFEQ_STUCK_IRREL_REFINES = prove
 (`!fe size sync actor io wh eq r d a b.
   (!d x.source_promiseRefines size sync(io d x)(\slots.source_cachedCallIO(r slots)d x)) /\
   (!d x.source_promiseRefines size sync(wh d x)(\slots.source_cachedCallWhnf(r slots)d x)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
    (\slots.source_cachedStuckIrrel(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_STUCK_IRREL;SOURCE_CACHED_STUCK_IRREL] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_STRUCT_ETA_CERT_REFINES;
   SOURCE_PROMISE_DEFEQ_STRUCT_UNIT_CERT_REFINES;SOURCE_PROMISE_PROOF_IRREL_REFINES]);;

let source_actual_promise_defeq_body_structural_theorems=[
 "SOURCE_PROMISE_DEFEQ_ETA_CTOR_SHAPE_REFINES",SOURCE_PROMISE_DEFEQ_ETA_CTOR_SHAPE_REFINES;
 "SOURCE_PROMISE_DEFEQ_TOWER_SLOTS_REFINES",SOURCE_PROMISE_DEFEQ_TOWER_SLOTS_REFINES;
 "SOURCE_PROMISE_DEFEQ_STRUCT_ETA_WITH_REFINES",SOURCE_PROMISE_DEFEQ_STRUCT_ETA_WITH_REFINES;
 "SOURCE_PROMISE_DEFEQ_STRUCT_ETA_CERT_REFINES",SOURCE_PROMISE_DEFEQ_STRUCT_ETA_CERT_REFINES;
 "SOURCE_PROMISE_DEFEQ_STRUCT_UNIT_CERT_REFINES",SOURCE_PROMISE_DEFEQ_STRUCT_UNIT_CERT_REFINES;
 "SOURCE_PROMISE_DEFEQ_STUCK_IRREL_REFINES",SOURCE_PROMISE_DEFEQ_STUCK_IRREL_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE DEFEQ STRUCTURAL VERIFIED] %s\n%!" name)
 source_actual_promise_defeq_body_structural_theorems;;
