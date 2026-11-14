(* The same normalized constructor fields and indices have exact frozen and
   installed readings. Only actual prior name support is required. *)
open Con_leche;;
open Source_recursive_reading_support;;
open Source_resolution_fields;;
let SOURCE_RETAINED_CTOR_FIELDS_FIT = prove
 (`!S cval env next out phi rho d n closed xs.
   source_retainedNames cval env next out /\ source_constsResolve env closed ==>
   (source_spineFit S next out phi rho(source_readCtorFields d n closed)xs <=>
    source_spineFit S cval env phi rho(source_readCtorFields d n closed)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLVED_SPINE_FIT THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_READ_CTOR_FIELDS_RESOLVES THEN ASM_REWRITE_TAC[]);;
let SOURCE_RETAINED_CTOR_INDEX_VALUES = prove
 (`!S cval env next out phi rho d n closed.
   source_retainedNames cval env next out /\ source_constsResolve env closed ==>
   MAP(\a. interp S next out a phi rho)(source_readCtorResults d n closed)=
   MAP(\a. interp S cval env a phi rho)(source_readCtorResults d n closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`env:kenv`;`d:num`;`n:num`;`closed:kexpr`]SOURCE_READ_CTOR_RESULTS_RESOLVES) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `a:kexpr`) THEN ASM_REWRITE_TAC[]);;
let SOURCE_RETAINED_CTOR_INDEX_VALUE = prove
 (`!S cval env next out phi rho d n closed iw.
   source_retainedNames cval env next out /\ source_constsResolve env closed ==>
   source_indexValue S next out phi iw rho(source_readCtorResults d n closed)=
   source_indexValue S cval env phi iw rho(source_readCtorResults d n closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_INDEX_VALUE] THEN
  ASM_MESON_TAC[SOURCE_RETAINED_CTOR_INDEX_VALUES]);;
let source_retained_ctor_readings_theorems=[
 "SOURCE_RETAINED_CTOR_FIELDS_FIT",SOURCE_RETAINED_CTOR_FIELDS_FIT;
 "SOURCE_RETAINED_CTOR_INDEX_VALUES",SOURCE_RETAINED_CTOR_INDEX_VALUES;
 "SOURCE_RETAINED_CTOR_INDEX_VALUE",SOURCE_RETAINED_CTOR_INDEX_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED CTOR READINGS VERIFIED] %s\n%!" name)source_retained_ctor_readings_theorems;;
