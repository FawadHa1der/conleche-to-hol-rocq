(* Exact targets and generated-recursion records from GenRec.lean. *)
open Con_leche;;
open Source_nest_records;;
open Source_class_read;;
let source_target_major_INDUCT,source_target_major_RECURSION = define_type
 "source_target_major = SourceTargetMajor kname (klevel list) (kexpr list) num num ((constant_val#num)list) (num option) (source_nest_ctor_nf list) (kexpr list)";;
let SOURCE_MAJORIND = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorInd(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x0`;;
let SOURCE_MAJORLEVELS = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorLevels(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x1`;;
let SOURCE_MAJORARGS = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorArgs(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x2`;;
let SOURCE_MAJORNUMPARAMS = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorNumParams(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x3`;;
let SOURCE_MAJORNUMINDICES = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorNumIndices(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x4`;;
let SOURCE_MAJORCTORS = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorCtors(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x5`;;
let SOURCE_MAJORMEMBER = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorMember(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x6`;;
let SOURCE_MAJORNFS = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorNfs(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x7`;;
let SOURCE_MAJOROPENERS = new_recursive_definition source_target_major_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7 x8. source_majorOpeners(SourceTargetMajor x0 x1 x2 x3 x4 x5 x6 x7 x8)=x8`;;
let SOURCE_DEFAULT_MAJOR = new_definition
 `source_defaultMajor=SourceTargetMajor NAnon [] [] 0 0 [] NONE [] []`;;
let source_class_field_INDUCT,source_class_field_RECURSION = define_type
 "source_class_field = SourceFieldOrdinary | SourceFieldRecursive num num";;
let source_class_ctor_INDUCT,source_class_ctor_RECURSION = define_type
 "source_class_ctor = SourceClassCtor constant_val num (source_class_field list) kexpr kexpr";;
let SOURCE_CTORVAL = new_recursive_definition source_class_ctor_RECURSION
 `!x0 x1 x2 x3 x4. source_ctorVal(SourceClassCtor x0 x1 x2 x3 x4)=x0`;;
let SOURCE_CTORNUMFIELDS = new_recursive_definition source_class_ctor_RECURSION
 `!x0 x1 x2 x3 x4. source_ctorNumFields(SourceClassCtor x0 x1 x2 x3 x4)=x1`;;
let SOURCE_CTORKINDS = new_recursive_definition source_class_ctor_RECURSION
 `!x0 x1 x2 x3 x4. source_ctorKinds(SourceClassCtor x0 x1 x2 x3 x4)=x2`;;
let SOURCE_CTORDECLARED = new_recursive_definition source_class_ctor_RECURSION
 `!x0 x1 x2 x3 x4. source_ctorDeclared(SourceClassCtor x0 x1 x2 x3 x4)=x3`;;
let SOURCE_CTORWALKED = new_recursive_definition source_class_ctor_RECURSION
 `!x0 x1 x2 x3 x4. source_ctorWalked(SourceClassCtor x0 x1 x2 x3 x4)=x4`;;
let source_class_gen_INDUCT,source_class_gen_RECURSION = define_type
 "source_class_gen = SourceClassGen num (kexpr list) (source_target_major list) (kexpr list) (source_class_slot list) ((source_class_ctor list)list) klevel (kexpr list)";;
let SOURCE_GENNUMPARAMS = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genNumParams(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x0`;;
let SOURCE_GENPARAMS = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genParams(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x1`;;
let SOURCE_GENCLASSES = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genClasses(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x2`;;
let SOURCE_GENFORMERTYS = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genFormerTys(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x3`;;
let SOURCE_GENSLOTS = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genSlots(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x4`;;
let SOURCE_GENCTORS = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genCtors(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x5`;;
let SOURCE_GENELIM = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genElim(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x6`;;
let SOURCE_GENPREFIX = new_recursive_definition source_class_gen_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6 x7. source_genPrefix(SourceClassGen x0 x1 x2 x3 x4 x5 x6 x7)=x7`;;
let SOURCE_TARGET_MAJOR_REBUILD = prove
 (`!m. SourceTargetMajor(source_majorInd m)(source_majorLevels m)(source_majorArgs m)(source_majorNumParams m)
   (source_majorNumIndices m)(source_majorCtors m)(source_majorMember m)(source_majorNfs m)(source_majorOpeners m)=m`,
  MATCH_MP_TAC source_target_major_INDUCT THEN REWRITE_TAC[SOURCE_MAJORIND;SOURCE_MAJORLEVELS;SOURCE_MAJORARGS;
   SOURCE_MAJORNUMPARAMS;SOURCE_MAJORNUMINDICES;SOURCE_MAJORCTORS;SOURCE_MAJORMEMBER;SOURCE_MAJORNFS;SOURCE_MAJOROPENERS]);;
let SOURCE_CLASS_CTOR_REBUILD = prove
 (`!c. SourceClassCtor(source_ctorVal c)(source_ctorNumFields c)(source_ctorKinds c)(source_ctorDeclared c)(source_ctorWalked c)=c`,
  MATCH_MP_TAC source_class_ctor_INDUCT THEN REWRITE_TAC[SOURCE_CTORVAL;SOURCE_CTORNUMFIELDS;SOURCE_CTORKINDS;SOURCE_CTORDECLARED;SOURCE_CTORWALKED]);;
let SOURCE_CLASS_GEN_REBUILD = prove
 (`!g. SourceClassGen(source_genNumParams g)(source_genParams g)(source_genClasses g)(source_genFormerTys g)
   (source_genSlots g)(source_genCtors g)(source_genElim g)(source_genPrefix g)=g`,
  MATCH_MP_TAC source_class_gen_INDUCT THEN REWRITE_TAC[SOURCE_GENNUMPARAMS;SOURCE_GENPARAMS;SOURCE_GENCLASSES;
   SOURCE_GENFORMERTYS;SOURCE_GENSLOTS;SOURCE_GENCTORS;SOURCE_GENELIM;SOURCE_GENPREFIX]);;
let source_class_records_theorems = [
 "SOURCE_TARGET_MAJOR_REBUILD",SOURCE_TARGET_MAJOR_REBUILD;
 "SOURCE_CLASS_CTOR_REBUILD",SOURCE_CLASS_CTOR_REBUILD;
 "SOURCE_CLASS_GEN_REBUILD",SOURCE_CLASS_GEN_REBUILD];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS RECORDS VERIFIED] %s\n%!" name)source_class_records_theorems;;
