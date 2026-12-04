def binary_to_decimal(binary: str) -> int:
	if not binary or any(digit not in "01" for digit in binary):
		raise ValueError("Input must contain only 0s and 1s")
	return int(binary, 2)


def decimal_to_binary(decimal: int) -> str:
	"""Convert a decimal integer to a binary string."""
	if not isinstance(decimal, int):
		raise TypeError("Input must be an integer")
	return format(decimal, "b")


def text_to_binary(text: str) -> str:
	"""Convert text to a space-separated binary string using UTF-8."""
	return " ".join(format(byte, "08b") for byte in text.encode("utf-8"))


def binary_to_text(binary: str) -> str:
	"""Convert space-separated 8-bit binary bytes to text using UTF-8."""
	if not binary or any(
		len(byte) != 8 or any(bit not in "01" for bit in byte)
		for byte in binary.split()
	):
		raise ValueError("Input must contain space-separated 8-bit binary bytes")
	return bytes(int(byte, 2) for byte in binary.split()).decode("utf-8")


if __name__ == "__main__":
	direction = input(
		"Convert (1) binary to decimal, (2) decimal to binary, "
		"(3) text to binary, or (4) binary to text? "
	).strip()
	value = input("Enter the value: ").strip()

	try:
		if direction == "1":
			print(binary_to_decimal(value))
		elif direction == "2":
			print(decimal_to_binary(int(value)))
		elif direction == "3":
			print(text_to_binary(value))
		elif direction == "4":
			print(binary_to_text(value))
		else:
			print("Choose 1, 2, 3, or 4.")
	except (ValueError, TypeError) as error:
		print(f"Invalid input: {error}")
