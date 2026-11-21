(* The executed group instantiation checks are retained alongside the
   finite derivation, so every frame hole keeps its actual former type. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
let SOURCE_POS_GROUP_INSTANCES = new_definition
 `source_posGroupInstances ctx (prog:source_nest_hole list) us ds grp <=>
   !p. MEM p grp ==> ?ni. source_nestInstType ctx(source_hiAt ctx(LENGTH prog))
    (SourceNestKey(FST(p:kname#kexpr))us ds)=INR(ni,SND p)`;;
let SOURCE_POS_INST_DERIV_RULES,SOURCE_POS_INST_DERIV_INDUCT,SOURCE_POS_INST_DERIV_CASES=new_inductive_definition
 `(!r env ctx prog dep kb e w.
    source_call_whnf r env dep e=INR w /\
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w ==>
    source_posInstDeriv r env ctx(SourcePosField prog dep kb e SourceOrdinary
      (if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))e then w else e))[]) /\
  (!r env ctx prog dep kb e a b k nb ts.
    source_call_whnf r env dep e=INR(EForall a b) /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(EForall a b) /\
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a /\
    source_posInstDeriv r env ctx(SourcePosField prog(SUC dep)(SUC kb)(source_inst1(EFVar dep a)0 b)k nb)ts ==>
    source_posInstDeriv r env ctx(SourcePosField prog dep kb e k(EForall a(source_abstract1 dep 0 nb)))ts) /\
  (!r env ctx prog dep kb e w i ty h.
    source_call_whnf r env dep e=INR w /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
    getAppFn w=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(getAppArgs w) /\
    LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
    source_posInstDeriv r env ctx(SourcePosField prog dep kb e
      (if i<source_hiAt ctx 0 then(if kb=0 then SourceRecursive(i-source_ctxNumParams ctx)else SourceReflexive(i-source_ctxNumParams ctx))else SourceInProgress)w)[]) /\
  (!r env ctx prog dep kb e w n us np cs ni cty grp ts.
    source_call_whnf r env dep e=INR w /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
    getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\ source_nestContainer ctx n=SOME(np,cs) /\
    LENGTH(getAppArgs w)=np+ni /\ ~(n=quotName) /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(source_drop np(getAppArgs w)) /\
    ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx(LENGTH prog))(source_take np(getAppArgs w)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np(getAppArgs w)))=INR(ni,cty) /\
    source_nthOption grp 0=SOME(n,cty) /\
    source_posInstDeriv r env ctx(SourcePosFrame prog us(source_take np(getAppArgs w))grp)ts ==>
    source_posInstDeriv r env ctx(SourcePosField prog dep kb e(SourceNested(~(kb=0)))w)
     [SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts]) /\
  (!r env ctx prog dep kb e w n us np cs ni cty grp ts.
    source_call_whnf r env dep e=INR w /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
    getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\ source_nestContainer ctx n=SOME(np,cs) /\
    LENGTH(getAppArgs w)=np+ni /\ ~(n=quotName) /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(source_drop np(getAppArgs w)) /\
    ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)(source_take np(getAppArgs w)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np(getAppArgs w)))=INR(ni,cty) /\
    MEM n(MAP FST grp) /\ source_posInstDeriv r env ctx(SourcePosFrame [] us(source_take np(getAppArgs w))grp)ts ==>
    source_posInstDeriv r env ctx(SourcePosField prog dep kb e(SourceNested(~(kb=0)))w)
     [SourcePosNode prog[](SourceNestKey n us(source_take np(getAppArgs w)))grp ts]) /\
  (!r env ctx prog us ds grp n cty cs ty ts.
    source_posGroupInstances ctx prog us ds grp /\
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
    source_call_infer r env(source_hiAt ctx(LENGTH prog))
      (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds)=INR ty /\
    source_posInstDeriv r env ctx(SourcePosCtors(source_posGroupStack ctx prog us ds grp)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs)ts ==>
    source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)ts) /\
  (!r env ctx prog hi us ds names holes.
    source_posInstDeriv r env ctx(SourcePosCtors prog hi us ds names holes[])[]) /\
  (!r env ctx prog hi us ds names holes cv nf cs crest ty sv ks nds body ts ts'.
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR sv /\
    source_posInstDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
    ~EX(\i. ~source_kindOrdinary(source_getDefault ks i SourceOrdinary) /\
      source_structUsedLater(source_closeTelescope nds hi body)0 i)(list_of_seq(\i. i)nf) /\
    source_nestResHead body /\ ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs body) /\
    source_posInstDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)ts' ==>
    source_posInstDeriv r env ctx(SourcePosCtors prog hi us ds names holes(CONS(cv,nf)cs))(APPEND ts ts')) /\
  (!r env ctx prog base j cur. source_posInstDeriv r env ctx(SourcePosTele prog base 0 j cur[][]cur)[]) /\
  (!r env ctx prog base n j a b k nd ks nds body ts ts'.
    source_posInstDeriv r env ctx(SourcePosField prog(base+j)0 a k nd)ts /\
    source_posInstDeriv r env ctx(SourcePosTele prog base n(SUC j)(source_inst1(EFVar(base+j)a)0 b)ks nds body)ts' ==>
    source_posInstDeriv r env ctx(SourcePosTele prog base(SUC n)j(EForall a b)(CONS k ks)(CONS nd nds)body)(APPEND ts ts'))`;;
let SOURCE_POS_INST_DERIV_FORGET = prove
 (`!r env ctx j ts. source_posInstDeriv r env ctx j ts ==> source_posDeriv r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_INST_DERIV_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  FIRST(List.map(fun th -> fun g -> try MATCH_MP_TAC th g with Failure _ -> MATCH_ACCEPT_TAC th g)
    (CONJUNCTS SOURCE_POS_DERIV_RULES)) THEN ASM_MESON_TAC[]);;
let SOURCE_POS_INST_FRAME_GROUP = prove
 (`!r env ctx prog us ds grp ts.
   source_posInstDeriv r env ctx(SourcePosFrame prog us ds grp)ts ==>
   source_posGroupInstances ctx prog us ds grp`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_INST_DERIV_CASES] THEN
  REWRITE_TAC[distinctness "source_pos_judgement";injectivity "source_pos_judgement"] THEN MESON_TAC[]);;
let SOURCE_POS_INST_NODE = new_definition
 `source_posInstNode ctx t <=> source_posGroupInstances ctx(source_posAnc t)
   (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`;;
let SOURCE_POS_INST_DERIV_NODES = prove
 (`!r env ctx j ts. source_posInstDeriv r env ctx j ts ==>
   ALL(source_posInstNode ctx)(source_posForest ts)`,
  MATCH_MP_TAC(derive_strong_induction(SOURCE_POS_INST_DERIV_RULES,SOURCE_POS_INST_DERIV_INDUCT)) THEN
  REWRITE_TAC[SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;ALL;ALL_APPEND;
   SOURCE_POS_INST_NODE;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_POS_INST_FRAME_GROUP]);;
let source_positivity_instantiated_derivation_theorems=[
 "SOURCE_POS_INST_DERIV_RULES",SOURCE_POS_INST_DERIV_RULES;
 "SOURCE_POS_INST_DERIV_INDUCT",SOURCE_POS_INST_DERIV_INDUCT;
 "SOURCE_POS_INST_DERIV_CASES",SOURCE_POS_INST_DERIV_CASES;
 "SOURCE_POS_INST_DERIV_FORGET",SOURCE_POS_INST_DERIV_FORGET;
 "SOURCE_POS_INST_FRAME_GROUP",SOURCE_POS_INST_FRAME_GROUP;
 "SOURCE_POS_INST_DERIV_NODES",SOURCE_POS_INST_DERIV_NODES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED DERIVATION VERIFIED] %s\n%!" name)source_positivity_instantiated_derivation_theorems;;
