(* Internal body induction for the positivity walk. The recursive-call
   contract is the smaller walk-fuel induction hypothesis; it is not an
   operational guard or an extra premise for the eventual block endpoint. *)
open Con_leche;;
open Source_actual_cached_nest_machine;;
open Source_actual_nest_core_monotone;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_nest_fields;;
open Source_nest_records;;
open Source_field_frames;;
open Source_frame;;
open Source_io_app;;
open Source_lambda;;
let SOURCE_CACHED_NEST_REC_SIM = new_definition
 `source_cachedNestRecSim mode env rec family <=>
   !pg:source_nest_hole list. !dep:num. !kb:num. !e nest st kind nd nest' next.
    source_frame dep e /\ source_cachedOK mode env st /\
    (rec pg dep kb e nest st:source_error+((source_nest_kind#kexpr#source_nest_state)#source_cached_state))=
      INR((kind,nd,nest'),next) ==>
    source_cachedOK mode env next /\ source_frame dep nd /\
    source_fuelRuns(\f.family f pg dep kb e nest)(kind,nd,nest')`;;
let SOURCE_ACTUAL_CACHED_NEST_FIELDS_STEP = prove
 (`!n rec prog base j cur nest st kinds domains body nest' next.
   source_actualCachedNestFields(SUC n)rec prog base j cur nest st=INR((kinds,domains,body,nest'),next) <=>
   ?a b kind nd middleNest middleCache ks ds.
    cur=EForall a b /\ rec prog(base+j)0 a nest st=INR((kind,nd,middleNest),middleCache) /\
    source_actualCachedNestFields n rec prog base(SUC j)(source_inst1(EFVar(base+j)a)0 b)
     middleNest middleCache=INR((ks,ds,body,nest'),next) /\ kinds=CONS kind ks /\ domains=CONS nd ds`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_FIELDS;SOURCE_CACHED_THROW;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_PURE_RUN;distinctness "sum";distinctness "kexpr";injectivity "kexpr";
   PAIR_EQ] THEN MESON_TAC[PAIR;FST;SND]);;
let SOURCE_ACTUAL_CACHED_NEST_FIELDS_SIMULATION = prove
 (`!n rec family mode env prog base j cur nest st kinds domains body nest' next.
   source_cachedNestRecSim mode env rec family /\
   (!pg dep kb e ns.source_fuelMonotone(\f.family f pg dep kb e ns)) /\
   source_frame(base+j)cur /\ source_cachedOK mode env st /\
   source_actualCachedNestFields n rec prog base j cur nest st=INR((kinds,domains,body,nest'),next) ==>
   source_cachedOK mode env next /\ LENGTH kinds=n /\ LENGTH domains=n /\
   source_rawFieldFrames(base+j)domains /\ source_frame(base+j+n)body /\
   source_fuelRuns(\f.source_nestFields(family f)prog base n j cur nest)(kinds,domains,body,nest')`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_FIELDS;SOURCE_CACHED_PURE_RUN;SOURCE_NEST_FIELDS;
     SOURCE_FUEL_RUNS_PURE;PAIR_EQ;LENGTH;SOURCE_RAW_FIELD_FRAMES;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_FIELDS_STEP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(base+j)a /\ source_frame(base+SUC j)(source_inst1(EFVar(base+j)a)0 b)`
   STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `source_frame(base+j)(EForall a b)` ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
     REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN
     ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middleCache /\ source_frame(base+j)nd /\
   source_fuelRuns(\f.family f prog(base+j)0 a nest)(kind,nd,middleNest)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_NEST_REC_SIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ LENGTH ks=n /\ LENGTH ds=n /\
   source_rawFieldFrames(base+SUC j)ds /\ source_frame(base+SUC j+n)body /\
   source_fuelRuns(\f.source_nestFields(family f)prog base n(SUC j)
    (source_inst1(EFVar(base+j)a)0 b)middleNest)(ks,ds,body,nest')`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH;SOURCE_RAW_FIELD_FRAMES;ADD_CLAUSES] THEN
  SUBGOAL_THEN `?f.family f prog(base+j)0 a nest=INR(kind,nd,middleNest) /\
   source_nestFields(family f)prog base n(SUC j)(source_inst1(EFVar(base+j)a)0 b)middleNest=
    INR(ks,ds,body,nest')` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN ASM_SIMP_TAC[SOURCE_NEST_FIELDS_CORE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_FIELDS;SOURCE_BIND_SUCCESS;FST;SND] THEN
    ASM_MESON_TAC[]]);;
let source_actual_cached_nest_fields_theorems=[
 "SOURCE_ACTUAL_CACHED_NEST_FIELDS_STEP",SOURCE_ACTUAL_CACHED_NEST_FIELDS_STEP;
 "SOURCE_ACTUAL_CACHED_NEST_FIELDS_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_FIELDS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NEST FIELDS VERIFIED] %s\n%!" name)source_actual_cached_nest_fields_theorems;;
