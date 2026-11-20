(* The accepted source pass supplies strong ordering for every recursive
   IH target, and thus the actual classified constructor's motive bounds. *)
open Con_leche;;
open Source_ctor_recursive_motives;;
open Source_block_seed_run;;
let SOURCE_CHECKED_CLASSES_RECURSIVE_ORDERED = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   source_recursiveSlotsOrdered 0(source_readSlots rd)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_READ_RECURSIVE_ORDERED]);;
let SOURCE_BLOCK_PASS_RECURSIVE_ORDERED = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_recursiveSlotsOrdered 0(source_readSlots(source_passReading q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP SOURCE_CHECKED_CLASSES_RECURSIVE_ORDERED th)));;
let SOURCE_PASS_GENERATED_RECURSIVE_ORDERED = prove
 (`!r fe p isRec q g. source_checkBlockPass r fe p isRec=INR q /\
   source_genSlots g=source_readSlots(source_passReading q) ==> source_recursiveSlotsOrdered 0(source_genSlots g)`,
  MESON_TAC[SOURCE_BLOCK_PASS_RECURSIVE_ORDERED]);;
let SOURCE_PASS_CTOR_RECURSIVE_MOTIVES = prove
 (`!r fe rawp isRec q env p tys ms c ca out g s ihs.
   source_checkBlockPass r fe rawp isRec=INR q /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_classCtorOf r env p tys(source_passReading q)ms c ca=INR out /\
   source_classMinorSlot(source_passReading q)c(cv_name(FST ca))=INR(s,ihs) ==>
   ALL(\row. source_fvarRange(source_motVar g(FST(SND row)))<=source_genNumParams g+s)(source_ihRows out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLASS_CTOR_RECURSIVE_MOTIVES THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_passReading q`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`ihs:(num#num)list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_PASS_GENERATED_RECURSIVE_ORDERED]);;
let source_pass_recursive_order_theorems=[
 "SOURCE_CHECKED_CLASSES_RECURSIVE_ORDERED",SOURCE_CHECKED_CLASSES_RECURSIVE_ORDERED;
 "SOURCE_BLOCK_PASS_RECURSIVE_ORDERED",SOURCE_BLOCK_PASS_RECURSIVE_ORDERED;
 "SOURCE_PASS_GENERATED_RECURSIVE_ORDERED",SOURCE_PASS_GENERATED_RECURSIVE_ORDERED;
 "SOURCE_PASS_CTOR_RECURSIVE_MOTIVES",SOURCE_PASS_CTOR_RECURSIVE_MOTIVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS RECURSIVE ORDER VERIFIED] %s\n%!" name)source_pass_recursive_order_theorems;;
