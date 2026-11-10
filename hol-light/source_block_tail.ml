(* Exact generated recursor and projection-table tail over explicit whole tables. *)
open Con_leche;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_block_constructors;;
open Source_nest_root;;
open Source_rec_stage;;
open Source_rec_store;;
open Source_table_records;;
open Source_projection_install;;
open Source_block_pass_records;;
open Source_block_pass;;
let SOURCE_CHECK_BLOCK_TAIL = new_definition
 `source_checkBlockTail r block q=let p=source_passShape q in let env=source_flattenEnv(source_passEnv q) in
   source_bind(source_checkBlockIdxSorts r env p(source_zip(source_bs_members p)(source_passFormers q)))(\unused.
   let env2=source_consBlockCtors(source_bs_nP p)(source_passCtors q)env in
   source_bind(source_genRecCheck r env2 p(source_blockNestedBit p(source_passKinds q))(source_passParams q)
     (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block)(\out.
   let env3=source_consBlockRecsT(Env_find env2)p 0 out env2 in
   source_checkBlockTables p(source_zip(source_bs_members p)(source_zip(source_passCtors q)(source_passSorts q)))
    (source_fullSetConsts(env_consts env3)(source_passEnv q))))`;;
let SOURCE_CHECK_BLOCK = new_definition
 `source_checkBlock r fe block p=
   source_bind(source_guard(source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
     source_nameNodup(source_memberNames p))SourceInvalid SourceDuplicateName)(\unused.
   source_bind(source_checkBlockPass r fe p(source_blockRawRec p))(source_checkBlockTail r block))`;;
let SOURCE_BLOCK_TAIL_RUN = prove
 (`!r block q result. source_checkBlockTail r block q=INR result <=>
   ?isorts out.
    source_checkBlockIdxSorts r(source_flattenEnv(source_passEnv q))(source_passShape q)
      (source_zip(source_bs_members(source_passShape q))(source_passFormers q))=INR isorts /\
    let env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
    source_genRecCheck r env2(source_passShape q)(source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
     (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out /\
    source_checkBlockTables(source_passShape q)
     (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))
     (source_fullSetConsts(env_consts(source_consBlockRecsT(Env_find env2)(source_passShape q)0 out env2))(source_passEnv q))=INR result`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_TAIL;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_CHECK_BLOCK_RUN = prove
 (`!r fe block p result. source_checkBlock r fe block p=INR result <=>
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\ source_nameNodup(source_memberNames p) /\
   ?q. source_checkBlockPass r fe p(source_blockRawRec p)=INR q /\ source_checkBlockTail r block q=INR result`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let source_block_tail_theorems = [
 "SOURCE_BLOCK_TAIL_RUN",SOURCE_BLOCK_TAIL_RUN;
 "SOURCE_CHECK_BLOCK_RUN",SOURCE_CHECK_BLOCK_RUN];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK TAIL VERIFIED] %s\n%!" name)source_block_tail_theorems;;
