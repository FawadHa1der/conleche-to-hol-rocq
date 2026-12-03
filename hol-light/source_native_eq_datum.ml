(* Eq's stored source datum keeps its native proof-valued injection. Its
   carrier/operator laws and equality with eqVal are proved separately.
   Index tuples use positive packing, independently of the source universe. *)
open Con_leche;;
open Source_ctor_sums;;

open Source_stored_lfp_data;;
open Source_stored_injection_law;;
open Source_recursive_candidate_frames;;
open Source_ctor_operator;;
let SOURCE_NATIVE_EQ_DATUM = new_definition
 `source_nativeEqDatum S cval env=SourceLfpDatum
   [eqName][uParamName]1 LZero [ESort(LParam uParamName);EBVar 0]
   (\m:num. [ESort(LParam uParamName);EBVar 0])(\m:num. [EBVar 1])
   (\phi:kname->num. \m:num. 1)
   (\m:num. [[]])(\m:num. [[EBVar 1]])(\m:num. [eqReflName])env cval
   (\phi params. source_ctorOperator S cval env phi 0(\m:num. 1)
     (\m:num. source_fieldTower S cval env phi params 1[EBVar 1])
     (source_candidateFrame S cval env phi params 1(\m:num. [EBVar 1])(\m:num. 1))
     (\m:num. [[]])(\m:num. [[EBVar 1]]))
   (\phi:kname->num. \m j:num. \xs:V list. st_pt S)`;;
let SOURCE_NATIVE_EQ_DATUM_RAW = prove
 (`!S cval env.
   source_lfpNames(source_nativeEqDatum S cval env)=[eqName] /\
   source_lfpLparams(source_nativeEqDatum S cval env)=[uParamName] /\
   source_lfpWidth(source_nativeEqDatum S cval env)=1 /\
   source_lfpParams(source_nativeEqDatum S cval env)=[ESort(LParam uParamName);EBVar 0] /\
   source_lfpFrozenEnv(source_nativeEqDatum S cval env)=env /\
   source_lfpFrozenValues(source_nativeEqDatum S cval env)=cval /\
   (!m. source_lfpOwnParams(source_nativeEqDatum S cval env)m=[ESort(LParam uParamName);EBVar 0] /\
        source_lfpIndices(source_nativeEqDatum S cval env)m=[EBVar 1] /\
        source_lfpFields(source_nativeEqDatum S cval env)m=[[]] /\
        source_lfpResults(source_nativeEqDatum S cval env)m=[[EBVar 1]] /\
        source_lfpCtorNames(source_nativeEqDatum S cval env)m=[eqReflName])`,
  REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_NAMES;SOURCE_LFP_LPARAMS;SOURCE_LFP_WIDTH;
   SOURCE_LFP_PARAMS;SOURCE_LFP_FROZENENV;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_OWNPARAMS;
   SOURCE_LFP_INDICES;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS;SOURCE_LFP_CTORNAMES]);;
let SOURCE_NATIVE_EQ_DATUM_LEVEL = prove
 (`!S cval env phi m. source_lfpLevel(source_nativeEqDatum S cval env)phi=0 /\
   source_lfpIndexLevel(source_nativeEqDatum S cval env)phi m=1`,
  REWRITE_TAC[SOURCE_LFP_LEVEL;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_SORT;SOURCE_LFP_INDEXLEVEL;LEVEL_EVAL]);;
let SOURCE_NATIVE_EQ_DATUM_FRAME = prove
 (`!S cval env phi params.
   source_lfpFrame S(source_nativeEqDatum S cval env)phi params=
    source_candidateFrame S cval env phi params 1(\m:num. [EBVar 1])(\m:num. 1)`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_LFP_FRAME;SOURCE_CANDIDATE_FRAME;SOURCE_NATIVE_EQ_DATUM;
   SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_MEMBERS;SOURCE_LFP_NAMES;
   SOURCE_LFP_INDICES;SOURCE_LFP_INDEXLEVEL;LENGTH;ONE;ADD_CLAUSES]);;
let SOURCE_NATIVE_EQ_DATUM_OPERATOR = prove
 (`!S cval env phi params.
   source_lfpOperator(source_nativeEqDatum S cval env)phi params=
    source_ctorOperator S cval env phi 0(source_lfpIndexLevel(source_nativeEqDatum S cval env)phi)
     (source_lfpIndexSpace S(source_nativeEqDatum S cval env)phi params)
     (source_lfpFrame S(source_nativeEqDatum S cval env)phi params)
     (source_lfpFields(source_nativeEqDatum S cval env))(source_lfpResults(source_nativeEqDatum S cval env))`,
  REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_FRAME;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_OPERATOR;
   SOURCE_LFP_INDEXLEVEL;SOURCE_LFP_INDEX_SPACE;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;
   SOURCE_LFP_INDICES;SOURCE_LFP_FIELDS;SOURCE_LFP_RESULTS]);;
let SOURCE_NATIVE_EQ_DATUM_INJECTION = prove
 (`!S cval env. source_lfpInjectionLaw S(source_nativeEqDatum S cval env)`,
  REWRITE_TAC[SOURCE_LFP_INJECTION_LAW;SOURCE_NATIVE_EQ_DATUM;SOURCE_LFP_INJECTION;
   SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;LEVEL_EVAL;SOURCE_INJECTION]);;
let source_native_eq_datum_theorems=[
 "SOURCE_NATIVE_EQ_DATUM_RAW",SOURCE_NATIVE_EQ_DATUM_RAW;
 "SOURCE_NATIVE_EQ_DATUM_LEVEL",SOURCE_NATIVE_EQ_DATUM_LEVEL;
 "SOURCE_NATIVE_EQ_DATUM_FRAME",SOURCE_NATIVE_EQ_DATUM_FRAME;
 "SOURCE_NATIVE_EQ_DATUM_OPERATOR",SOURCE_NATIVE_EQ_DATUM_OPERATOR;
 "SOURCE_NATIVE_EQ_DATUM_INJECTION",SOURCE_NATIVE_EQ_DATUM_INJECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ DATUM VERIFIED] %s\n%!" name)source_native_eq_datum_theorems;;
