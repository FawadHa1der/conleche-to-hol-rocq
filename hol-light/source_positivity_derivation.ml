(* A syntactic derivation of the actual positivity transitions, indexed by
   their finite forest. The rules retain executed guards and concrete keys;
   no semantic carrier or recursion property occurs in this definition. *)
open Con_leche;;
open Source_nest_walk;;
open Source_positivity_tree;;
let source_pos_judgement_INDUCT,source_pos_judgement_RECURSION=define_type
 "source_pos_judgement = SourcePosField (source_nest_hole list) num num kexpr source_nest_kind kexpr | SourcePosTele (source_nest_hole list) num num num kexpr (source_nest_kind list) (kexpr list) kexpr | SourcePosCtors (source_nest_hole list) num (klevel list) (kexpr list) (kname list) (kexpr list) ((constant_val#num)list) | SourcePosFrame (source_nest_hole list) (klevel list) (kexpr list) ((kname#kexpr)list)";;
let SOURCE_POS_DERIV_RULES,SOURCE_POS_DERIV_INDUCT,SOURCE_POS_DERIV_CASES=new_inductive_definition
 `(!r env ctx prog dep kb e w.
    source_call_whnf r env dep e=INR w /\
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w ==>
    source_posDeriv r env ctx(SourcePosField prog dep kb e SourceOrdinary
      (if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))e then w else e))[]) /\
  (!r env ctx prog dep kb e a b k nb ts.
    source_call_whnf r env dep e=INR(EForall a b) /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(EForall a b) /\
    ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a /\
    source_posDeriv r env ctx(SourcePosField prog(SUC dep)(SUC kb)(source_inst1(EFVar dep a)0 b)k nb)ts ==>
    source_posDeriv r env ctx(SourcePosField prog dep kb e k(EForall a(source_abstract1 dep 0 nb)))ts) /\
  (!r env ctx prog dep kb e w i ty h.
    source_call_whnf r env dep e=INR w /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
    getAppFn w=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(getAppArgs w) /\
    LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
    source_posDeriv r env ctx(SourcePosField prog dep kb e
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
    source_posDeriv r env ctx(SourcePosFrame prog us(source_take np(getAppArgs w))grp)ts ==>
    source_posDeriv r env ctx(SourcePosField prog dep kb e(SourceNested(~(kb=0)))w)
     [SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts]) /\
  (!r env ctx prog dep kb e w n us np cs ni cty grp ts.
    source_call_whnf r env dep e=INR w /\
    source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w /\
    getAppFn w=EConst n us /\ ~MEM n(source_ctxNames ctx) /\ source_nestContainer ctx n=SOME(np,cs) /\
    LENGTH(getAppArgs w)=np+ni /\ ~(n=quotName) /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)(source_drop np(getAppArgs w)) /\
    ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)(source_take np(getAppArgs w)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us(source_take np(getAppArgs w)))=INR(ni,cty) /\
    MEM n(MAP FST grp) /\ source_posDeriv r env ctx(SourcePosFrame [] us(source_take np(getAppArgs w))grp)ts ==>
    source_posDeriv r env ctx(SourcePosField prog dep kb e(SourceNested(~(kb=0)))w)
     [SourcePosNode prog[](SourceNestKey n us(source_take np(getAppArgs w)))grp ts]) /\
  (!r env ctx prog us ds grp n cty cs ty ts.
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
    source_call_infer r env(source_hiAt ctx(LENGTH prog))
      (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds)=INR ty /\
    source_posDeriv r env ctx(SourcePosCtors(source_posGroupStack ctx prog us ds grp)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs)ts ==>
    source_posDeriv r env ctx(SourcePosFrame prog us ds grp)ts) /\
  (!r env ctx prog hi us ds names holes.
    source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes[])[]) /\
  (!r env ctx prog hi us ds names holes cv nf cs crest ty sv ks nds body ts ts'.
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR sv /\
    source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
    ~EX(\i. ~source_kindOrdinary(source_getDefault ks i SourceOrdinary) /\
      source_structUsedLater(source_closeTelescope nds hi body)0 i)(list_of_seq(\i. i)nf) /\
    source_nestResHead body /\ ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs body) /\
    source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)ts' ==>
    source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes(CONS(cv,nf)cs))(APPEND ts ts')) /\
  (!r env ctx prog base j cur. source_posDeriv r env ctx(SourcePosTele prog base 0 j cur[][]cur)[]) /\
  (!r env ctx prog base n j a b k nd ks nds body ts ts'.
    source_posDeriv r env ctx(SourcePosField prog(base+j)0 a k nd)ts /\
    source_posDeriv r env ctx(SourcePosTele prog base n(SUC j)(source_inst1(EFVar(base+j)a)0 b)ks nds body)ts' ==>
    source_posDeriv r env ctx(SourcePosTele prog base(SUC n)j(EForall a b)(CONS k ks)(CONS nd nds)body)(APPEND ts ts'))`;;
let source_positivity_derivation_theorems=[
 "SOURCE_POS_DERIV_RULES",SOURCE_POS_DERIV_RULES;
 "SOURCE_POS_DERIV_INDUCT",SOURCE_POS_DERIV_INDUCT;
 "SOURCE_POS_DERIV_CASES",SOURCE_POS_DERIV_CASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY DERIVATION VERIFIED] %s\n%!" name)source_positivity_derivation_theorems;;
