	.att_syntax
	.text
	.p2align	5
	.global	probe_si64
	.global	probe_si32
	.global	probe_si16
	.global	probe_si8
	.global	probe_ui64
	.global	probe_ui32
	.global	probe_ui16
	.global	probe_ui8
	.global	probe_u64
	.global	probe_u32
	.global	probe_u16
	.global	probe_u8
	.type	probe_si64, %function
probe_si64:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_si64
	movq	(%rsp), %rsp
	ret
	.type	probe_si32, %function
probe_si32:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_si32
	movq	(%rsp), %rsp
	ret
	.type	probe_si16, %function
probe_si16:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_si16
	movq	(%rsp), %rsp
	ret
	.type	probe_si8, %function
probe_si8:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_si8
	movq	(%rsp), %rsp
	ret
	.type	probe_ui64, %function
probe_ui64:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_ui64
	movq	(%rsp), %rsp
	ret
	.type	probe_ui32, %function
probe_ui32:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_ui32
	movq	(%rsp), %rsp
	ret
	.type	probe_ui16, %function
probe_ui16:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_ui16
	movq	(%rsp), %rsp
	ret
	.type	probe_ui8, %function
probe_ui8:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_ui8
	movq	(%rsp), %rsp
	ret
	.type	probe_u64, %function
probe_u64:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_u64
	movq	(%rsp), %rsp
	ret
	.type	probe_u32, %function
probe_u32:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_u32
	movq	(%rsp), %rsp
	ret
	.type	probe_u16, %function
probe_u16:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_u16
	movq	(%rsp), %rsp
	ret
	.type	probe_u8, %function
probe_u8:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	add_u8
	movq	(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
