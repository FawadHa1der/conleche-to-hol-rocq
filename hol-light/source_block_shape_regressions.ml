(* Rejection belongs to the outer pair match, including when only one
   region is empty. The recognized nonempty branch remains exact. *)
open Con_leche;;
open Source_block_parts;;
let SOURCE_BLOCK_SHAPE_NO_FORMERS = prove
 (`!np block cs rs. source_blockSplit block=SOME([],cs,rs) ==> source_blockShape np block=NONE`,
  SIMP_TAC[SOURCE_BLOCK_SHAPE;PAIR_EQ;distinctness "list"]);;
let SOURCE_BLOCK_SHAPE_NO_RECURSORS = prove
 (`!np block cvs cs. source_blockSplit block=SOME(cvs,cs,[]) ==> source_blockShape np block=NONE`,
  SIMP_TAC[SOURCE_BLOCK_SHAPE;PAIR_EQ;distinctness "list"]);;
let SOURCE_BLOCK_SHAPE_EMPTY = prove
 (`!np. source_blockShape np []=NONE`,
  GEN_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_SHAPE_NO_FORMERS THEN
  MAP_EVERY EXISTS_TAC[`[]:(constant_val#num#num)list`;`[]:(constant_val#num#num#rec_rule list)list`] THEN
  REWRITE_TAC[SOURCE_BLOCK_SPLIT]);;
let SOURCE_BLOCK_SHAPE_FORMER_ONLY = prove
 (`!np cv caps. source_blockShape np[CIIndAll cv caps]=NONE`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_SHAPE_NO_RECURSORS THEN
  MAP_EVERY EXISTS_TAC[`[cv:constant_val]`;`[]:(constant_val#num#num)list`] THEN
  REWRITE_TAC[SOURCE_BLOCK_SPLIT;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_BLOCK_SHAPE_RECURSOR_ONLY = prove
 (`!np cv mi rp rules. source_blockShape np[CIRec cv mi rp rules]=NONE`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_BLOCK_SHAPE_NO_FORMERS THEN
  MAP_EVERY EXISTS_TAC[`[]:(constant_val#num#num)list`;`[(cv:constant_val,mi:num,rp:num,rules:rec_rule list)]`] THEN
  REWRITE_TAC[SOURCE_BLOCK_SPLIT;SOURCE_BLOCK_SPLIT_CTORS;SOURCE_BLOCK_SPLIT_RECS;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_BLOCK_SHAPE_NONEMPTY = prove
 (`!block c r. source_blockSplit block=SOME([MK_constant_val c[](ESort LZero)],[],[(MK_constant_val r[](EBVar 0),0,1,[])]) /\
   ~MEM c source_reservedBasisNames /\ ~MEM r source_reservedBasisNames ==>
   source_blockShape 0 block=SOME(SourceBlockShape[SourceMemberShape(MK_constant_val c[](ESort LZero))0 []]
    [SourceRecShape(MK_constant_val r[](EBVar 0))1 0 1 []]0 NAnon LZero F(uc_equiv LZero LZero=SOME T))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_SHAPE;LET_DEF;LET_END_DEF;SOURCE_BLOCK_MEMBER_COUNTS;
    SOURCE_FIND;SOURCE_BLOCK_REC_TARGET_OF;SOURCE_STRIP_PIS;getAppFn;SOURCE_OPTION_MAP;
    SOURCE_BLOCK_COUNTS;SOURCE_PI_BINDERS;cv_type;cv_lparams;cv_name;LENGTH;MAP;ALL;
    SOURCE_BLOCK_GROUPS;SOURCE_ZIP;FST;SND;HD;ADD_CLAUSES;LE_0;SUB_0;GSYM ONE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COND_ID;SOURCE_STRIP_PIS]);;
let source_block_shape_regressions=[
 "SOURCE_BLOCK_SHAPE_NO_FORMERS",SOURCE_BLOCK_SHAPE_NO_FORMERS;
 "SOURCE_BLOCK_SHAPE_NO_RECURSORS",SOURCE_BLOCK_SHAPE_NO_RECURSORS;
 "SOURCE_BLOCK_SHAPE_EMPTY",SOURCE_BLOCK_SHAPE_EMPTY;
 "SOURCE_BLOCK_SHAPE_FORMER_ONLY",SOURCE_BLOCK_SHAPE_FORMER_ONLY;
 "SOURCE_BLOCK_SHAPE_RECURSOR_ONLY",SOURCE_BLOCK_SHAPE_RECURSOR_ONLY;
 "SOURCE_BLOCK_SHAPE_NONEMPTY",SOURCE_BLOCK_SHAPE_NONEMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK SHAPE REGRESSIONS VERIFIED] %s\n%!" name)source_block_shape_regressions;;
