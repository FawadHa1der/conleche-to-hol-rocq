(* Exact full-arity calls fix the restored parameter-prefix length even
   when erasure has removed the original free-variable annotations. *)
open Con_leche;;
open Source_restored_call_indices;;
open Source_erased_return_shape;;
open Source_hole_restored_arity;;
let SOURCE_RESTORED_HOLE_PREFIX_LENGTH = prove
 (`!leaf i ty f holeName holeLevels saved name us params indices.
   getAppFn leaf=EFVar i ty /\ f i=SOME(mkAppN(EConst holeName holeLevels)saved) /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) /\
   LENGTH indices=LENGTH(getAppArgs leaf) ==> LENGTH saved=LENGTH params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(getAppArgs(source_replaceFVars f leaf))=LENGTH(saved:kexpr list)+LENGTH(getAppArgs leaf)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;LENGTH_APPEND;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(AP_TERM `\e:kexpr. LENGTH(getAppArgs e)`
   (ASSUME `source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`)) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_APP_ARGS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;LENGTH_MAP;LENGTH_APPEND;EQ_ADD_RCANCEL]);;
let SOURCE_RESTORED_NAMED_PREFIX_LENGTH = prove
 (`!leaf f leafName leafLevels name us params indices np.
   getAppFn leaf=EConst leafName leafLevels /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) /\
   LENGTH(getAppArgs leaf)=np+LENGTH indices ==> LENGTH params=np`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(getAppArgs(source_replaceFVars f leaf))=LENGTH(getAppArgs leaf)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;LENGTH_MAP];ALL_TAC] THEN
  MP_TAC(AP_TERM `\e:kexpr. LENGTH(getAppArgs e)`
   (ASSUME `source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`)) THEN
  ASM_REWRITE_TAC[SOURCE_ERASE_APP_ARGS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;LENGTH_MAP;LENGTH_APPEND;EQ_ADD_RCANCEL] THEN MESON_TAC[]);;
let source_restored_hole_prefix_length_theorems=["SOURCE_RESTORED_HOLE_PREFIX_LENGTH",SOURCE_RESTORED_HOLE_PREFIX_LENGTH;
 "SOURCE_RESTORED_NAMED_PREFIX_LENGTH",SOURCE_RESTORED_NAMED_PREFIX_LENGTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED HOLE PREFIX LENGTH VERIFIED] %s\n%!" name)source_restored_hole_prefix_length_theorems;;
